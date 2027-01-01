# The scale of a curvature average in a larger open patch

29 December 2026 · Proof for review · [Segment and midpoint calculations](WILSON_QUIET_PATHS.md) · [Potential estimates](WILSON_WIDE_PATCH_POTENTIAL.md)

## 1. Estimate and frame comparison

Use the [patch assumptions](WILSON_CHART_ROWS.md#1-setting-and-scales), with $B=\sqrt b$, $g=1/B$, $s_0\asymp\sqrt B$, $c\sqrt B\le L\le C B^{3/4}$. For any one orientation in a Coulomb section on an open cube of side comparable to $L$, and deterministic weights $|w_i|\le C r^{-4}$ supported in a box of side $C r$, we have
$$
           \boxed{\displaystyle
                F(w)=\sum_i w_i F_i=O_p(r^{-2}),
                        \qquad c\sqrt B\le r\le C L.}               \tag{1}
$$
The weights may reach the walls of the section. Its ambient periodic volume must allow the enlarged cubes in the chart argument. We use the same conventions on negligible events throughout.

First consider an interior list in a working section, with room for all the radius-$O(s_0)$ stencils. In [the notation of (2) in the path calculation](WILSON_QUIET_PATHS.md#2-derivatives-in-a-frame), with $H_i$ comparing a segment transport or a second section to this one, we claim
$$
           \boxed{\displaystyle
       \sum_i w_i H_i F_i=O_p(B^{-3/2}+B^{-1/8}r^{-2}).}            \tag{2}
$$
Here the paths can have lengths $O(L)$ and the second section can end right at some tested faces. The comparison is made after a common choice of root in the intersection. In particular (2) is available for a smaller section abutting the walls of the tested box and compared to a working section of the same order or larger with the indicated extra room. All patch sides used to bound (2) are at most $C B^{3/4}$ and at least $c\sqrt B$.

To prove (2), call a scalar component on the left $Y$. Use the short formula $F_i=\delta(\beta_{i,s_0}r_\cdot)+O_p(g)$ on the first factor of $\mathbb E Y^{2k}$. Its residual costs at most $C_k B^{-3/2}\|Y\|_{2k}^{2k-1}$ since $H_i=O_p(B^{-1/2})$. For the derivative on the same $H_i$ the leading contraction is zero because $\operatorname{ad}_u u=0$ in each color. The remaining coefficient has norm bounded by
$$
           C_k \sum_i |w_i|\sum_e |\beta_{i,s_0}(e)|
                   \left(g B^{-1/2} l_i(e)+g^2 b_i(e)\right)
                       \le C'_k B^{-3/2}.
$$
For the partner derivative, the summed absolute coefficient at any fixed $e$ on the first side is bounded in moment norms by
$$
                 C_p B^{-1/2} r^{-4}\sum_i |\beta_{i,s_0}(e)|
                                           \le C'_p r^{-4}.
$$
On the other side
$$
            \sum_e\|D_eY\|_p
               \le C_p (gL+B^{-1/2}(1+g L))\le C'_p B^{-1/4}
$$
by the path derivative bound and the rooted derivative of $F_i$. In fact the $K_2$ sum multiplied by $g^2$ costs $O(g^2 L^2)$. Thus the coefficient of $\|Y\|_{2k}^{2k-2}$ is at most $C_k B^{-1/4} r^{-4}$ by Hölder. Solving the resulting inequality gives (2), with lower moments by monotonicity. It is important here to sum the short $\beta$ kernel on its own support, which has radius $O(\sqrt B)$, independently of the diameter of the weights.

## 2. Recovering the curvature bound

First take the working section to be a sufficiently large enclosing cube so the paths and stencils all fit. For the orientation $\mu\nu$ use time $\mu$, test the two parities of $\nu$ slots in one spectator coordinate separately, reserving the opposite parity and both spectator directions. At each step reach the measured tail from the same spatial root on the reserved parity by first walking along $\nu$, then along the other two spatial coordinates. A time prefix connects these roots. Each path is a bounded number of straight segments, and its transverse slots are distinct. The masks and path choice are as in [the earlier transport proof](WILSON_LARGE_PATCH_TRANSPORT.md#2-accurate-averages-on-the-interior).

Apply [the many-step inequality (2)](WILSON_TIME_TRANSPORTED_CURVATURE.md#2-paths-of-untested-links) with the deterministic correction $c_g^{-n_i}$ of [the attenuation calculation](WILSON_QUIET_PATHS.md#3-correcting-the-auxiliary-attenuation). Its squared-weight budget is $O(\sum_i w_i^2)=O(r^{-4})$. The time cost is bounded by the period assumption since the number of consecutive steps is $O(L)$. In a common frame this bounds the norm of the sum transported by noisy midpoints by $O_p(r^{-2})$. Average out the auxiliary noises conditionally and make the corrected replacement by normalized arithmetic midpoints. Its error is $O_p(g^4L)=O_p(r^{-2})$. A field-dependent common rotation of the sum back into the working section does not change the norm. Thus $\sum_i w_i P_i F_i=O_p(r^{-2})$. Equation (2) now proves (1) in the working section since $B^{-3/2}\le C r^{-2}$. Add the two parity sums.

For an arbitrary cube of the stated sizes, put the same faces in a sufficiently enlarged surrounding working section, and apply the preceding proof there. With their roots fixed in the intersection, (2) for the two sections transfers the result to the original cube. Arbitrary rooting gives the same norm. This gives (1) through the walls without a derivative estimate for a short stencil extending outside its own working section.

Only unconditional probability norms have been estimated. In a moment calculation with an exterior fixed, conditional Jensen is available after the derivatives have been evaluated inside a patch. The auxiliary paths in this proof need not be differentiated with respect to exterior information.

