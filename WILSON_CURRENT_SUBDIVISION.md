# Subdivision of the four link currents

26 December 2026 · Proof for review · [Isotropic paths](WILSON_ISOTROPIC_ALIASES.md) · [Exact stencil checks](scripts/wilson_current_subdivision.py) · [Data](data/wilson_current_subdivision.json) · [Finite algebra](UnifiedTheory/Audit/WilsonCurrentSubdivision.lean)

## 1. An all-depth estimate on the full link space

Use [the 79 paths varying with direction](WILSON_ISOTROPIC_ALIASES.md#2-exact-matrix-calculation) and the polynomial gauge shift of [Gemini MH1W §1.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1W_SUNIFORM_CURVED_NEUMANN_AND_G1VAR_DERIVATIVES.md). In the Fourier conventions of the first link the shifted observation is
$$
 \widetilde Q_{ij}(k)=Q_{ij}(k)+\frac{g_i(q)e_j(k)}{16}P_j(x),\qquad
 P_j=1-\frac12\sum_{a\ne j}x_a+\frac13\sum_{a<b,\ a,b\ne j}x_a x_b .
$$
Here $q=2k$ modulo $2\pi$, $x_a=\sin^2(k_a/2)$, $e_j=1-e^{-ik_j}$, and $g_i=e^{iq_i}-1$. The shift disappears on testing with a transverse coarse current. Denote the full real-space map by $\widetilde Q$ as well. Write $Q_{[s]}$ for the **shifted** map down $s$ levels and $N=2^s$. On the lattice cover set
$$
 T=8\,\widetilde Q^*,\qquad
 (DJ)_i(X)=J_i(X)-J_i(X-e_i^{\rm lat}),                               \tag{1}
$$
where $e_i^{\rm lat}$ is the positive coordinate step and $D$ retains four components. This normalization of $T$ preserves a constant current density. For a refinement by $N$ let $\|\,\cdot\,\|_{2,\rm av}$ use counting measure divided by $N^4$ before taking square roots, with the original input unit cell of volume one. The sup norm uses the largest absolute component.

**Theorem.** On the full link space, including longitudinal data,
$$
 \begin{aligned}
 \|D T^s J\|_{2,\rm av}^2&\le(17/18)^s\|DJ\|_2^2,\\
 \|T^s J\|_{2,\rm av}&\le C\|J\|_2,\qquad
 \|T^s J\|_\infty\le C N^{\gamma}\|J\|_\infty,\qquad
             \gamma=\log_2\sqrt{35/18}<1/2 .                         \tag{2}
 \end{aligned}
$$
In particular for the full array of aliases in unitary normalization,
$$
    \boxed{\displaystyle
      \|Q_{[s]}(q)\|_{2\to2}\le C/N,\qquad
      \sum_\ell \|Q_{[s],\ell}(q)\|_{2\to2}^2\le 4C^2/N^2 .}          \tag{3}
$$
The bound extends to a complex strip of any fixed width at the cost of a width-dependent constant. This gives the rate needed for the many-alias problem in MH1W without requiring a contraction at each single step in the unmodified link norm. The constants are independent of the number of steps. The proof will also give a local version needed for the curvature estimate.

## 2. An exact recursion on directional differences

Write a refined vertex as $y=2X+\mathbf1_S$ with $S$ the set of odd coordinates, $r=|S|$. Let $A_S f(X)$ be the uniform average of $f$ at the $2^r$ coarse corners $X+\sum_{j\in S}b_j e_j^{\rm lat}$, $b_j=0,1$. Then
$$
                  D(TJ)(y)=M_S\, A_S(DJ)(X) .                        \tag{4}
$$
Here are the entire matrices. Split any vector $d$ orthogonally into its constant part and a vector of sum zero. The constant part is multiplied by zero when $r$ is even and one when $r$ is odd. The sum-zero space is preserved. On it write $a=\sum_{i\in S}d_i$. The entries of $M_S d$ are

| $r$ | $j\in S$ | $j\notin S$ |
|---:|:---|:---|
| 0 | | $-4d_j/3$ |
| 1 | $7d_j/3$ | $d_j/3-2a/3$ |
| 2 | $2a/3$ | $2d_j/3-a/3$ |
| 3 | $a/3$ | $d_j$ |
| 4 | $0$ | |

For a derivation, the middle double in direction $j$ supplies $A_{S\setminus\{j\}} J_j(X)$ to $(TJ)_j(y)$ by the tensor product weights. Its longitudinal difference is $A_S d_j$ for even $y_j$ and zero otherwise, with $d=DJ$. The other terms are coarse differences followed by depositing the two sides of a step at each endpoint. More explicitly the factor $g_i(q)$ in the adjoint contributes $-d_i$ in real space. The $e_j$ factor deposits with one sign on the link starting at the coarse vertex and the opposite sign on the link ending there. In the actual connectors for output $i\ne j$, the transverse stencil in the other two axes has symbol
$$
 F(x_a,x_b)=1-(x_a+x_b)/2+x_ax_b/3 .
$$
Its coefficients for a displacement with $r'=0,1,2$ nonzero entries, each $\pm1$, are $7/12,1/12,1/48$ respectively. For the shift with symbol $P_j$ in the other three axes they are $1/2,1/24,1/48,0$ for $r'=0,1,2,3$. These follow by expanding $x_a=(2-e^{ik_a}-e^{-ik_a})/4$.

The coefficient of either stencil before the longitudinal difference has absolute prefactor $8/4=2$ from (1) and the path derivative, reversing sign for the shift. Taking the difference doubles the prefactor, averaging between adjacent coarse vertices in direction $j$ when $j$ is odd. Transverse odd coordinates contribute the other corner averages. Thus, with
$$
 c=(7/3,2/3,1/3,0),\qquad b=(2,1/3,1/3,0),\qquad d_{\rm all}=\sum_i d_i ,
$$
the full matrix before splitting has rows
$$
 \begin{cases}
 d_j+c_r\sum_{i\notin S,\ i\ne j}d_i-b_r d_{\rm all} & j\notin S,\\
 -c_{r-1}\sum_{i\notin S}d_i+b_{r-1}d_{\rm all}& j\in S .
 \end{cases}                                                        \tag{5}
$$
This proves (4) and the table. The same formulas work for the unshifted map on divergence-free currents, because $d_{\rm all}=0$ there. Color is passive.

## 3. The squared norm

For a sum-zero vector $d$, the five sums of $|M_S d|^2$ over sets of cardinalities $0,1,2,3,4$ are, in that order,
$$
             \frac{1}{9}\big(16,68,40,12,0\big)\,|d|^2 .
$$
Indeed for $S=\{j\}$ the contribution is $(|d|^2+64|d_j|^2)/9$. For a pair it is $(4\sum_{j\notin S}|d_j|^2+14|a|^2)/9$, and $\sum_{i<j}|d_i+d_j|^2=2|d|^2$. For a triple missing $j$ it is $4|d_j|^2/3$. Thus on this space $\frac1{16}\sum_S M_S^* M_S=(17/18)I$. The eigenvalue on constants is $1/2$ and the two spaces are orthogonal after each map.

The corner average commutes with $M_S$. Apply Jensen to $A_S M_S d$ and sum over $X$, translating each corner back. This proves the first estimate of (2) by iteration, also with periodic or real Bloch boundary conditions. The middle doubles alone have normalized norm at most one by the same averaging argument. The extra terms described before (5) have normalized norm at most a fixed constant times the norm of $DJ$. Thus
$$
       \|T^{s+1}J\|_{2,\rm av}\le
           \|T^s J\|_{2,\rm av}+C_1(17/18)^{s/2}\|DJ\|_2 .
$$
Sum the geometric series and use $\|DJ\|_2\le2\|J\|_2$.

## 4. The exceptional parity and the pointwise estimate

Apply (4)–(5) just to the sum-zero part of $D$. Its sup norm after $n$ steps is denoted by $d_n$. The constant part is bounded separately by its initial sup norm. Every row in the table has norm at most $4/3$ on sum-zero data, except the odd component when $S=\{j\}$. For the even component in the row $r=2$ use $d_j+d_{j'}/3$ with $j'$ the other even component. The exceptional output is $7/3$ times the average of two neighboring $j$ components along direction $j$.

After at least one refinement such a neighboring average has absolute value at most $5/6$ times the **previous** sup norm. To see this take one even and one adjacent odd $j$ coordinate. Let $B$ be the common set of other odd coordinates. Call the input vectors averaged over the $B$ corners, on the coarse side of the even point and on the neighboring coarse side, $u,v$ respectively. The even output uses $u$ and the odd one uses $(u+v)/2$. For $|B|=0,1,2,3$ the average of the outputs is respectively
$$
 \begin{array}{c|l|c}
 |B| & \text{average} & \text{sup bound}\\ \hline
 0 & -u_j/12+7v_j/12 & 2/3\\
 1 & u_j/3-u_i/6+(v_j+v_i)/6,\quad B=\{i\} & 5/6\\
 2 & u_j/2+(u_i-v_i)/12,\quad i\notin B\cup\{j\}& 2/3\\
 3 & u_j/2 & 1/2 .
 \end{array}
$$
This covers both orders of the two endpoints. Consequently
$$
          d_{n+1}\le\max\{(4/3)d_n,(35/18)d_{n-1}\}
                    \quad(n\ge1),\qquad d_1\le(7/3)d_0 .
$$
Since $4/3<\sqrt{35/18}<\sqrt2$, $d_n\le C(35/18)^{n/2}d_0$. The sup norm of the middle interpolation is at most one and all remaining terms are bounded by a constant times the sup norm of $D$. Summing as in §3 gives the last estimate of (2).

## 5. Complex momenta and local estimates

At scale $N=2^s$ the ordinary counting $\ell^2$ norm of $T^s$ is at most $C N^2$. Since $Q_{[s]}^*=N^{-3}T^s$, this proves the first inequality in (3) by the unitary fiber decomposition. The second follows by summing squared Hilbert-Schmidt norms, using just four rows. For complex continuation, in cell coordinates a row block of $T^s$ depends on only a fixed number of neighboring coarse cells. Indeed at each step the input index differs from half the output index by a bounded number, and the geometric sum is bounded in coarse units. The map from one input cell to one output cell has norm at most $CN^2$ by (2). Therefore multiplying by the finite number of complex cell phases costs a bounded factor on a fixed strip. The unitary change from cell coordinates to aliases continues as an ordinary finite Fourier matrix times diagonal phases $e^{\pm i q\cdot y/N}$, $0\le y_i<N$, with bounded norm in either direction on that strip. For the adjoint use transpose at negative frequency. This proves the stated complex bound. It uses no maximum principle with constants increasing in $s$.

For a cube of side $R$ fine sites with $1\le R\le N$ one has the useful local bound
$$
 \boxed{\displaystyle \|T^s J\|_{\ell^2(\text{cube})}
       \le C R^2(N/R)^\gamma\|J\|_{\ell^\infty(\text{parents})}.}    \tag{6}
$$
Choose $h$ with $R\le2^h<2R$. Before the last $h$ steps only a bounded number of sites are needed, by the support argument. Their sup norm is bounded by the last estimate of (2) with $s-h$ in place of $s$. Set the other entries to zero at that stage and use the counting $\ell^2$ estimate for $T^h$. Here the parent set includes all original input sites that can affect that bounded stencil, a bounded enlargement in original cells. The proof works for cell data with complex phases on the cover.

In a shell of radii comparable with $R$ a kernel bounded by $C R^{-3}$ has counting $\ell^2$ norm $O(R^{-1})$ in four dimensions. The product with (6) is $O(R(N/R)^\gamma)$, summable over dyadic shells up to $N$ with sum $O(N)$. Multiplication by $N^{-3}$ then gives the scale $N^{-2}$ for a differentiated inverse Laplacian against a lifted source. One still needs cancellation at the low pole, locality of the precision and an argument for the nonlinear stationary field.

The [stencil check](scripts/wilson_current_subdivision.py) constructs the adjoint by walking all the directed paths, adds the polynomial shift, and compares its longitudinal differences on each unit impulse with (5). The [Lean checks](UnifiedTheory/Audit/WilsonCurrentSubdivision.lean) cover scalar steps.

