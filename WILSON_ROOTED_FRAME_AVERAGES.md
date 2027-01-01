# Combining time crossings in a common four-dimensional frame

29 December 2026 · Ordinary Wilson estimate for review · [Many crossings](WILSON_TIME_TRANSPORTED_CURVATURE.md) · [Moving frames](WILSON_PAIRED_GAUGE_CAPACITY.md) · [Two radii](WILSON_TWO_RADIUS_ROTATION.md)

## 1. The estimate

Fix an orientation $\mu\nu$ of the elementary plaquettes in a four-dimensional periodic Wilson lattice with coefficient $\beta$ multiplying each half trace. Write $g=\beta^{-1/2}$ and $A=\beta^\epsilon$ for any fixed small $\epsilon>0$. Let $p_x$ be **any** site frames on a box, and let
$$
       W_{xy}=p_x U_{xy}p_y^{-1},\qquad
       F_x^p=\operatorname{Im} W_{x,\mu\nu}.
$$
Here $W_{x,\mu\nu}$ is the oriented product of transformed links about the plaquette based at $x$. Assume $|1-W_{xy}|\le C g A$ on the box. This assumption need only be checked on the realized field.

Use a deterministic real test $w$ of scale $d\ge1$ supported on a coordinate cube of side $O(d)$, with $|w|\le C d^{-4}$ and first differences $\le C d^{-5}$, using a containing box with a constant multiple of $d$ available on each side. Take injective boxes with a temporal span strictly shorter than the corresponding period. For any polynomial list of such tests and boxes of polynomial volume, with probability $1-O_N(\beta^{-N})$ for every fixed $N$, simultaneously for **all** qualifying frames,
$$
                  \boxed{\displaystyle
      \left|\sum_x w(x) F_x^p\right|
                         \le C'(g A d^{-2}+g^2 A^2).}               \tag{1}
$$
The event can be taken on the original field alone. Uniformity in the frames is useful because they may use the tested links, and they need to match the frames in the force estimate. The bound need not be smaller than its second term on the largest boxes. In scaled variables the leading scale $d^{-2}$ replaces the $d^{-3/2}$ from one time step at a time.

## 2. Auxiliary frames rooted on the same line

Take $\mu$ as time and use temporal gauge throughout the steps involved. This does not fix a gauge of the remaining spatial links. Keep the root at the same spatial vertex $o$ near the center at every time. Enlarge each supporting spatial cube by a small margin, giving an open spatial grid of side comparable to $d$ and at least four. Split the $\nu$ links in the grid into two masks by parity of one spectator coordinate. Test one mask at a time, reserving the other mask and both spectator directions. Each missing $\nu$ link has a detour of length three in the reserved graph, including at a boundary by choosing the inward neighboring layer.

Introduce the [Gaussian midpoints](WILSON_MIDPOINT_DOMINATION.md#1-what-is-conditioned-on) on the reserved slots on each crossing. On this graph minimize the maximum transformed unit-link chord of the normalized midpoint connections, with frame the identity at $o$. This can be done by first setting a fixed rooted spanning tree to identity, then choosing a measurable minimizer in this representative. The last choice must respect common conjugation to use the multistep estimate. The following construction makes this possible.

In tree coordinates take the vector list of imaginary components of the remaining midpoints in a fixed order. If two are nonparallel, use the first nonzero vector and then the first independent vector to construct an oriented orthonormal frame by Gram–Schmidt. Rotate to these coordinates, make a measurable compact minimizing choice there with root identity, and undo the rotation. This is equivariant under common conjugation, including the two equivalent choices of quaternion lift. There are at least two independent off-tree edges, and the continuous noises give the degeneracies probability zero. Alternatively assign the identity correction in the tree coordinates on the degenerate set. A measurable minimum in the fixed coordinates follows by compactness and continuity, for example by successive finite closed covers of shrinking diameter and selection of the first cell meeting the current minimizer set.

Write $b_{t,x}$ for these auxiliary frames in temporal gauge. Under spatial gauges they transform by left multiplication at the root and right inverse multiplication at $x$. In particular for real coefficients $v_{t,x}$ the three-vector
$$
            \sum_{t,x} v_{t,x}\,Y_{t,x},\qquad
     Y_{t,x}=\operatorname{Ad}_{b_{t,x}}\operatorname{Im}U_{(t,x),\mu\nu}
$$
on the tested mask, with zero at the other bases, is covered by [the exponential bound (1)](WILSON_TIME_TRANSPORTED_CURVATURE.md#1-result). The coefficient on a tested slot depends only on the reserved midpoints of its step and needs the single exceptional vertex $o$. The time cost is at most $100e^6(1+\beta)^3$ since the interval is shorter than one period. The one-component tail at $g A\|v\|_2$ is bounded by a polynomial in $\beta$ times $2e^{-A^2/2}$. All uses below involve polynomially many such tests on each mask separately. No independence between masks or time steps is assumed.

## 3. Paying for both changes of frame

The Gaussian perturbations have norm at most $g A$ up to an absolute constant on the same probability scale. For any qualifying four-dimensional frame, both the initial spatial link and the final link transported back to the initial endpoints have chord $O(g A)$ there. The latter uses the two intervening time links. Thus the reserved midpoint connection in that frame has the same bound. It is an admissible competitor after a common rotation to set the root to identity, so each auxiliary frame also gives this bound.

Define $O_t(x)=\operatorname{Ad}_{p_{t,x}b_{t,x}^{-1}}$ in temporal gauge. It rotates $Y$ to $F^p$ on the mask. Along each reserved edge the difference of $O_t$ is at most $C g A$ by the two connection bounds. The detours give the same estimate up to a constant on all edges. At the root $O_t(o)=\operatorname{Ad}_{p_{t,o}}$ and
$$
       \|O_{t+1}(o)-O_t(o)\|\le CgA,
                    \qquad \sup_x\|O_t(x)-O_t(o)\|\le C d g A .    \tag{2}
$$
The first inequality follows from the transformed **time link** at $o$. It is important to keep the root fixed by the auxiliary construction.

For the spatially constant term at time $t$ use the partial sums of $\sum_x w(t,x)Y_{t,x}$ through each time in the interval, in a common temporal gauge. Each sum is $O(g A d^{-2})$ simultaneously, by the bound of §2 since its squared weight is $O(d^{-4})$. Discrete summation by parts against $O_t(o)$ now costs
$$
                     O\big(g A d^{-2}(1+d g A)\big).               \tag{3}
$$
This step uses the deterministic variation in (2) after taking the norms of the partial sums. Conditioning the exponential estimate on the four-dimensional frame could invalidate it.

For the remaining spatial variation use the ordinary vertex grid of the face bases, with free gradient $D_3$. At each time write
$$
    Y_t=\bar Y_t + D_3^* J_t,\qquad
            J_t=D_3(D_3^*D_3)^\dagger Y_t .
$$
Each entry of $J_t$ is $O(g A)$ simultaneously. Indeed the rows of the last operator are bounded in squared sum by an absolute constant, by the three-dimensional inverse-gradient kernel of order $(1+|x-y|)^{-2}$ on comparable free grids. See [the one-step construction](WILSON_COULOMB_PATCH_MOMENTS.md#4-from-counting-norms-to-a-uniform-chart). Apply §2 to those rows at a single step and to the mean, giving also $|\bar Y_t|\le Cg A d^{-3/2}$. In the sum with $w(t,x)(O_t(x)-O_t(o))$ the mean costs in total $O(g^2 A^2 d^{-1/2})$. The spatial first difference of this matrix weight is $O(g A d^{-4})$ by (2) and the test assumptions. Move the divergence onto the matrix weight. The $O(d^4)$ entries of the resulting pairing with $J_t$ therefore cost $O(g^2 A^2)$ in total.

Adding (3), the two spatial costs and the two masks proves (1). For bounded $d$ one can also just use the small-link assumption. Every estimate on the high-probability joint event holds for all four-dimensional frames at once. The event of violation by any such frame is measurable by compactness, depends only on the original links, and is contained after extension in the exceptional joint event. This removes the auxiliary variables.

For the earlier open Coulomb patches the conclusion applies at every interior scale covered by the geometry, with arbitrarily small fixed exponent loss by selecting the chart with that loss. It makes no claim that the second error in (1) has the square-sum gain.
