# Sampling all spatial positions at different times

28 December 2026 · Proof for review under the trace assumptions · [Diagonal transfer](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights) · [Earlier isolation result](WILSON_DIAGONAL_ISOLATION.md) · [Spectral application](WILSON_TIMED_VISIBILITY.md)

## 1. A bounded reading on the unit torus

Take the original isotropic Wilson law on a unit four-torus, $n$ ticks per unit, with $n$ eventually divisible by each fixed integer. Use true bulk subtraction per site and the compact real bounds of [the integer lift](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/transport.md#1-a-cube-statement) at all positive ratios. For the quantitative rate also assume the limiting bound
$$
             \limsup_n\log Z_n(w,2,1,1)\le Cw^{-3},
             \qquad w=1/N,\quad N=1,2,\ldots .                       \tag{1}
$$
This is the [short-clock input](WILSON_SMOOTH_SHIFTS.md#2-real-estimates-used-in-the-proof). Each $N$ is fixed **before** taking the mesh limit. We use the original axial and both two-height diagonal transfers, including their nonnegative path kernels. The arguments do not require a transfer for a blocked action.

Fix a spatial axis $x$, an odd integer $m\ge9$, and $c=1/m$. In $\mathbb R/\mathbb Z$ put
$$
 D=\{0,1,3,4,5,8\}\subset\mathbb Z/12,\qquad
 A=\bigcup_{d\in D}[d/12-1/30,d/12+1/30].
$$
Use the following set of points and all lattice links with both endpoints in it, with the other two spatial coordinates unrestricted,
$$
 \mathcal A_m=\{(t,x): c/8\le t\le 15c/8,\quad
                     m(x+t),\ m(x-t)\in A\bmod 1\}.                 \tag{2}
$$
For **each** $x$ this set contains a neighborhood $|\Delta t|+|\Delta x|\le c/120$ around some $(t_0,x)$ with $c/4\le t_0<5c/4$. In fact write $24mx=k+e$, $k$ a nearest integer. Since $D+D=\mathbb Z/12$, choose $r,s\in D$ with $k=r+s\bmod12$. Choose $t_0$ in the stated interval with $12m(x+t_0)=r+e/2\bmod12$. Then $12m(x-t_0)=s+e/2\bmod12$. Both errors are at most $1/4$ in units where the allowed radius is $2/5$. This also leaves room for rounding and a fixed number of extra ticks. The observation may depend jointly on its entire set of links.

Let $F$ be any complex measurable function of these links, $|F|\le1$, allowed to vary with $n$. Reflect across time zero, conjugating the value and reversing the orientation of reflected temporal links. With $\tau$ denoting translation of a support, form
$$
 C_n(u,v)=\mathbb E_n[(\theta F)\tau_{(1/2+u+v,\,u-v)}F].
                                                                    \tag{3}
$$
On ticks with $|u|,|v|<r_0=c/1000$ these functions have subsequential continuous limits on compact real subsquares, with convergence also along moving grid points. Every such limit $C$ has
$$
 H(y)= C(y/2,-y/2),\qquad
          H\text{ holomorphic on }|y|<c/20000,\qquad
          \log |H(y)|\le C_0 m^4 .                                 \tag{4}
$$
Without (1) the last upper bound can be replaced by a finite constant depending on $m$.

## 2. Keeping the two sets apart

In the projection $t+x$ the first set of readings lies in $m^{-1}A$ (full circular preimage), the second in its translate by $1/2+2u$. In $t-x$ the first lies in the preimage of $-A$ and the second in its translate by $1/2+2v$. Since $D$ and $D+6$ are disjoint and cover the residues, and $m$ is odd, **all** the unperturbed band centers on either circle together form the grid of spacing $c/12$. Their radii are $c/30$, leaving gaps $c/60$.

For the first projection use the diagonal time step $(1,1)$, for the second $(1,-1)$, in $(t,x)$. In either case there are $n/2$ diagonal steps of time on the torus, spatial period $n$ in the other diagonal and closing translation $n/2$ up to sign. Enlarge each occupied band to radius $c/30+c/1000$ in height at zero displacement. Take the ends on even height walls, using divisibility or rounding outward. Fix a seam in a remaining gap. Displacements use even height changes. Each occupied band and each intervening free gap, the seam gap taken as a whole, has thickness greater than $nc/500$ in diagonal **steps** throughout the indicated real motions, for large $n$. There is room for the support of every observed link strictly inside the prescribed bands.

## 3. A joint mark across disconnected bands

Fix $v$ on the real grid and use the first reading. Moving $u$ translates all the occupied bands of the second observation by the same number of diagonal steps. On the lift cut at the seam no band crosses the cut. In the coordinates of each band the transverse positions are fixed, including any relative turns inherited from the lift. Thus the same joint function is evaluated on the list of band paths for every grid value of $u$. Only the intervening gap lengths change, with slopes $0,n,-n$. The same statement holds with $u,v$ exchanged in the other reading.

Here is a norm argument that allows arbitrary dependence between bands. Write $K$ for the diagonal transfer in bulk units and $U$ for the unitary closing. Keep all path integrations in the occupied bands and use operators $K^{z_j}$ in the free gaps with their lengths affine in the complex argument. On the null space take the multiplier zero. These kernels are holomorphic as Hilbert–Schmidt vectors throughout the strip. The multilinear form on the gap kernels is continuous. Indeed take absolute values, discard the bounded joint function, then integrate the positive paths in each occupied band. This gives its ordinary kernel $K^{a_j}$ with $a_j$ its thickness. The resulting cyclic integral of nonnegative kernels, with the closing a permutation of wall variables, is at most
$$
       \prod_j \|K^{a_j}\|_2\,\||K^{z_j}(\cdot,\cdot)|\|_2
       =\prod_j
          \big(\operatorname{Tr}K^{2a_j}
                   \operatorname{Tr}K^{2\Re z_j}\big)^{1/2}.          \tag{5}
$$
Use the Hilbert–Schmidt bound for a cycle of at least two kernels, first for simple kernels or by Cauchy–Schwarz and composition. The modulus inside the norm is **entrywise**. The bulk scalars multiply to the same factor as on the original torus. Its unshifted normalizing integral in bulk units is at least one. The construction interpolates (3) for one variable at a time on $|\Re u|<r_0$ or $|\Re v|<r_0$ and has the bound (5). There is no decomposition of $F$ into product readings at a cost depending on dimension.

Put $w=1/(1000m)$. For $b\ge nw$ use positivity in spectrum and power monotonicity to get
$$
 \log\operatorname{Tr}K^b
 \le (b/(nw))\,\log\operatorname{Tr}K^{nw}
 \le (b/(nw))\,\log Z_n(w,2,1,1).                                  \tag{6}
$$
For the second comparison the unshifted diagonal periods in plane coordinates, up to reversing $x$, are $(nw,nw)$ and $(n,-n)$. Subtracting $1/w$ copies of the first period gives $(0,-2n)$. Drop the axial closing translation of the resulting rectangular trace. The site counts and bulk factors agree. As $\sum_j(a_j+\Re z_j)=n/2$, (5) costs at most $\log Z_n(w,2,1,1)/(2w)$ in the log, giving the stated power in (4).

## 4. The spatial displacement

Cauchy bounds in one complex variable at a time give equicontinuity on compact real grids, and hence subsequential convergence as stated. Normal families with grid approximants to the other real variable give separate holomorphic extensions with modulus at most $M=\exp(C_1m^4)$ or the corresponding fixed-$m$ bound. To be explicit, on $[-r_0/2,r_0/2]^2$ rescale both intervals to $[-1,1]$. Move the contour for the larger index of a double Chebyshev coefficient to the ellipse of parameter 2 in that variable. Its semimajor axis is $5/4<2$. The coefficients are bounded by $4M\,2^{-\max(i,j)}$, so the series converges normally with bound $C_2 M$ on the product of ellipses of parameter $2^{1/4}$. It agrees on the real square by uniqueness of the coefficients. Each rescaled ellipse contains the disc of radius $1/10$. Taking $(u,v)=(y/2,-y/2)$ gives (4). Only even spatial shifts were used for this last restriction. The [next step](WILSON_TIMED_VISIBILITY.md) handles that issue explicitly.

