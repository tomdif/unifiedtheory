# Local tests in one larger Coulomb frame

29 December 2026 · Proof for review · [Large chart](WILSON_CHART_ASSEMBLY.md) · [Differentiation](WILSON_LARGE_FRAME_DERIVATIVE.md) · [Long paths](WILSON_LONG_SEGMENT_PRODUCTS.md)

## 1. Statement

Use [the chart and scales (1)–(2)](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion), $g=1/B$, small side $s=\lfloor B^{1-\delta/4}\rfloor$, $M=1+\lceil (L-1)/s\rceil$, $\epsilon=\delta/500$, $\ell=\log(2B)$. Use fixed probability moments, with $O_{p,\ell}$ allowing a fixed power of $\ell$. Write $P$ for the large cube. For the [deterministic tests](WILSON_SIGNED_PATCH_ROWS.md#2-three-quantities-to-be-estimated) at every $1\le r\le C L$, including the walls of $P$, put $r_0=\min(r,s)$. We have
$$
 \boxed{\begin{aligned}
        F(w)&=O_p(r_0^{-2}),\\
        a(w)&=O_p(r_0^{-1})+O_{p,\ell}(B^\epsilon M/s),\\
  \sum_l w_l\,a_l\times a_{j(l)}
           &=O_{p,\ell}(r_0^{-1}+B^\epsilon M/s).
 \end{aligned}}                                                       \tag{1}
$$
Here the two logs in the third line have fixed bounded offset. A sum of bounds means that the norm is at most the sum of the stated orders. We can restrict to $r\le s$, since above that one may partition the test into $O((r/s)^4)$ subboxes and use the factor $(s/r)^4$ in their weights.

## 2. The two estimates involving links

Split the deterministic test according to the active coarse cubes of [the joining proof](WILSON_COARSE_FRAMES.md#1-cover-and-inputs), choosing one index at each tail where its interpolation weight is positive. Only a bounded number of cubes are involved since $r\le s$. Each chosen chart contains also the relevant fixed shifts for large $s$. There the final change of frame has gradient bounded by $C g\ell^2 B^\epsilon M/s$ by §4 of that proof. The scaled log differs from the rotated local one by at most $C\ell^2 B^\epsilon M/s$. Over each tested piece we can replace the rotation by a single constant rotation, at cost $C g\ell^2 B^\epsilon M$ times an individual log magnitude. Use paths of length $O(s)$ in the product of the interpolation intervals, including a bounded collar for the shifts. The estimate for the gradient holds there by the same active-stencil proof. Since $gs\le C$, the resulting cost is bounded in every fixed moment by $C_p\ell^2 B^\epsilon M/s$. For the product use equivariance of the cross product and Hölder, with bounded individual moments in both charts. Negligible events have negligible costs by the chart convention. Now apply [the local bounds (1)](WILSON_SMOOTHED_PATCH_BOUNDS.md#1-result-and-curvature-recurrence) after factoring out the constant rotation for each piece. Its possible field dependence does not affect a norm. This proves the last two lines.

## 3. Testing faces

For $r\le s$ choose one working cube $Q$ of side a sufficiently large fixed multiple of $s$, with the test well inside it. It may extend across a boundary of $P$. Fix a common root in the intersection. We show
$$
             F_P(w)-F_Q(w)=O_{p,\ell}(g s\, r^{-2}).                \tag{2}
$$
This implies the first line of (1) by the local bound in $Q$. All faces in (2) lie in the intersection, and a comparison of magnitudes permits rerooting the two cubes first.

Use [the two-frame insertion proof](WILSON_PATH_INSERTION.md#1-comparison-of-frames) with $Q$ as the working patch and $P$ the other patch. The first factor uses the comparable force **only in $Q$** and all its differentiated inputs lie in $Q$. The relative rotation $P_i=r_i^P(r_i^Q)^{-1}$ obeys $I-P_i=O_p(g s)$ from a path of length $O(s)$ in the intersection and bounded link moments. At an input $e$ in the intersection $\|P_e-P_i\|_p\le C_p g(1+|e-i|)$ by the same argument. For derivatives the large frame satisfies [formula (5)](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart), with the additional absolute bound for the generators. These facts give the residual and same-transport derivative estimates of §§1–2 of the insertion proof, with $x$ replaced by $g s$. Outside $P$ the derivative of its section vanishes.

For the partner calculation use the derivative sums of [the variable test proof (1)](WILSON_VARIABLE_TEST_ROWS.md#1-the-two-derivative-sums) restricted to $j\in Q$, with prefactor $s$ in the weighted sum. This restriction is valid because the short insertions for (2) there also have support in $Q$. The relative rotations divided after subtraction from identity by $g s$ satisfy both bounds, since the sum of a single $K_3$ over $Q$ costs at most $C s$ and $K_3*K_3$ is bounded. Thus the combined normalized velocity $h$ of that proof still has those bounds in $Q$, as does its restriction rotated by $P_e$ to $P\cap Q$. Extend that restriction by zero inside the rest of $P$ and denote it by $h'$.

We verify the only new input, that $\zeta_P(h')/s$ has the restricted bounds despite the larger size of $P$. Fix the center $y_0$ of $Q$, and put $\omega_l=(1+|l-y_0|_\infty/s)^{-3}$. The [inverse kernel (4)](WILSON_LARGE_FRAME_DERIVATIVE.md#2-inverse-kernels) gives
$$
       \|\zeta_y(h')\|_p\lesssim_\ell s\omega_y,\qquad
            \sup_y\sum_l K_3(y,l)\omega_l\le C s.
$$
For the first use the $K_3$ row bound on $Q$ and $C s^4 K_3(y,y_0)$ at large distance. For the second sum on the ball of radius $C s$ and then use $O(t)$ for the $K_3$ sum on each annulus of radius $t$.

Apply [the exact differentiated equation (6)](WILSON_LARGE_FRAME_DERIVATIVE.md#3-raw-derivatives-on-the-large-chart). The derivative of $h'$ obeys both restricted sums, so its contribution after the inverse and division by $s$ does also by the $K_3$ sum on $Q$. At derivative input $j\in Q$, the remaining part costs at most
$$
      C_p\ell^C g\sum_{l\in P}K_3(y,l)\omega_l
          \big(K_4(l,j)+g K_3(l,j)+g K_3(o,j)\big).
$$
Summing over $j\in Q$ costs $C_p\ell^C g s(1+g s)$. Summing with $s K_3(z,j)$ for arbitrary $z$ costs at most
$$
   C_p\ell^C s g\sum_l K_3(y,l)\omega_l
             \big(K_3(z,l)+g K_2(z,l)+g K_2(z,o)\big)
            \le C'_p\ell^{C'}s g(1+g s)
$$
by the two bounded product sums and the bound with $\omega_l$. This proves the needed restricted derivative estimates. In particular no term here requires $gL$ to be small.

Now (3) and the subsequent short insertion in [§3 of the comparison](WILSON_PATH_INSERTION.md#3-derivative-on-a-partner) give precisely the partner cost $C_p\ell^C(g s)^2 r^{-4}$ against the moment two orders lower. All other input bounds from $Q$ are already available by [the local iteration](WILSON_SMOOTHED_PATCH_BOUNDS.md#4-finite-iteration). This proves (2) and finishes the proof of (1). Notice that at the largest $r$ the first line of (1) gives $s^{-2}$, with no gain yet from the number of small cubes.

