# Compactness, lower bound and recovery for the adjoint form at side proportional to $\sqrt b$

27 December 2026 · Proof for review · [Derivative and energy splitting](WILSON_ADJOINT_SATURATION.md) · [Spectral consequences](WILSON_MESOSCOPIC_SPECTRUM.md)

## 1. Statement

Use a deterministic sequence with the properties of [the saturation calculation](WILSON_ADJOINT_SATURATION.md#3-saturation-of-the-trace-gives-the-tensor-law), including (1)–(5) there and the averaged frame defects tending to zero. Put $C=(0,L)^d$, $h=L/m$ and use $L^{-d}dz$ throughout. Identify site fields with cell constants and write
$$
           w_b(x)= A_b(x)^T f_b(x),\qquad
     q_b(f)=\|G f\|^2,\qquad G=\sqrt b D_U,\quad h\sqrt b\to1.
$$
Use internal bonds for Neumann. For Dirichlet add the squared differences across all exterior bonds with zero value off the cube, again scaled by $b/m^d$. Thus each missing neighbor adds one copy of $b |f(x)|^2/m^d$.

If $\|f_b\|^2+q_b(f_b)$ stays bounded then $w_b$ is precompact in $L^2$. Along any convergent subsequence with limit $w$,
$$
   \begin{aligned}
        \|f_b-A_b w_b\|&\longrightarrow0,\qquad
                    \|f_b\|\longrightarrow\|w\|_{L^2},\\
            \liminf q_b(f_b)&\ge q(w)
                      :=\int_C (|\nabla w|^2+a|w|^2)\,dz/L^d .        \tag{1}
   \end{aligned}
$$
Here $w\in H^1(C;\mathbb R^3)$, with $w\in H^1_0$ in the Dirichlet case. Conversely for any $w$ in this domain there are fields with these norm and coordinate limits and $q_b(f_b)\to q(w)$. Recovery can be linear on any fixed finite-dimensional smooth test space with the test boundary convention of §4.

## 2. Compactness in the moving frames

The amplitudes $|f_b|$ have ordinary first differences bounded in $L^2$ after division by $h$, by the reverse triangle inequality and orthogonality. They are precompact in $L^2$. Explicitly, for a fixed integer $k$, partition each axis at the nearest lattice cell boundaries to the $k$ equal intervals, and replace each field by its averages on the product blocks. On rectangles with at most $n$ sites per side, the difference from the mean in $\ell^p$, $p=1,2$, costs at most $C_d n$ times the interior differences in $\ell^p$. In one dimension this follows by telescoping every pair, Jensen and Hölder. Average in one axis at a time by commuting contractions to get the product claim. Thus the approximation error for $|f_b|$ is at most $C(L/k+h)$ in $L^2$. At fixed $k$ the block constants have convergent subsequences and the limiting partition is fixed. Diagonals prove precompactness. In particular $|f_b|^2$ is uniformly integrable in the cell representation.

Write $A=A_b$. The identity
$$
     \sqrt b\,(w_b(x)-w_b(x'))
         = A_x^T (G f_b)_e+(G A)_e^T R_e f_b(x')                    \tag{2}
$$
bounds the scaled ordinary differences of $w_b$ in $L^1$ by Cauchy, bounded degree, contraction of $A$ and (4) of the saturation calculation. The same block argument in $L^1$ gives precompactness there. Since $|w_b|\le|f_b|$, uniform integrability of the squares upgrades this to $L^2$ (truncate and use $L^1$ convergence on bounded values). Also
$$
         |f_b-A w_b|\le\|I-AA^T\|_{\rm op}|f_b|.
$$
The defect is at most one and tends to zero in measure. Uniform integrability gives the first limit in (1). The same reasoning for $|f_b|^2-|w_b|^2$ proves the norm limit. Polarization gives preservation of inner products for simultaneous converging sequences.

## 3. Weak derivative and the lower bound

For each direction identify an internal edge field with its value on the initial cell and set it to zero on the terminal layer. Against any smooth test vector $\psi_\nu$ on the closed cube, in the normalized edge pairing the right side of (2) can be replaced up to $o(1)$ by
$$
                         A_x^T(\mathcal P_b G f_b)_e .                \tag{3}
$$
For the first term this follows because the edge field $A_x\psi_\nu(z_x)$ differs from its projection by $o(1)$ in norm. On good tiles use (3) of the saturation calculation for $A$ and replace each smooth test by a constant per tile and direction, incurring $O(lh)$. Off those interiors use the vanishing edge fraction and contraction. For the second term pair $GA$ against the matrices
$$
                          (R_e f_b(x'))\psi_\nu(z_x)^T .
$$
They have bounded norm and also differ from their projections by $o(1)$ in norm. Inside the tiles use the terminal part of the same estimate for $f_b$. Off them use bounded degree and uniform integrability on the vanishing site fraction of endpoints. Now $\|\mathcal P_b GA\|\to0$ proves the claim. These estimates are in the physical frames of the initial sites, with the same tree gauge applied to both factors in a pairing.

The fields (3) have squared norm at most $\|\mathcal P_b G f_b\|^2$. For tests compactly supported in $C$, discrete summation by parts on the left of (2), $h\sqrt b\to1$ and strong $L^2$ convergence identify every weak $L^2$ limit of (3) with $-\partial_\nu w$. This gives
$$
         \int_C|\nabla w|^2\,dz/L^d
                            \le\liminf\|\mathcal P_b G f_b\|^2.
$$
For Dirichlet perform that summation on the zero extension to all space. The additional left-hand differences across exterior bonds have bounded $L^2$ norm by the exterior cost and contraction, hence go weakly to zero as their support shrinks. The right side (3) extends by zero. This proves the zero extension of $w$ belongs to $H^1$ and gives the zero trace on the cube. Equivalently contract its support a little about the center and mollify to approximate by compactly supported smooth functions. Finally $\|f_b\|_+^2\to\|w\|_{L^2}^2$ by the negligible exceptional fraction and uniform integrability. Use the additive bound (2) of the saturation calculation. This proves (1).

## 4. Recovery

First take $u$ smooth on the closed cube for Neumann or smooth compactly supported in $C$ for Dirichlet. Put $f_b(x)=A_x u(z_x)$, so $w_b\to u$ in $L^2$ and $\|f_b\|\to\|u\|$ by the frame defects. Write $u_x=u(z_x)$. On internal bonds
$$
          (G f_b)_e= A_x\sqrt b\,(u_x-u_{x'})+(G A)_e u_{x'} .
$$
The first term has squared norm tending to the Dirichlet integral of $u$, by the convergence of the differences to the negative derivatives, the negligible last layers and the averaged orthogonality defect. The second has squared norm tending to $a\|u\|^2$ by (5) of the saturation calculation, with the test values changed by $O(h)$ at bounded total trace. The cross term tends to zero. Indeed the field of matrices $A_x\sqrt b\,(u_x-u_{x'}) u_{x'}^T$ is within $o(1)$ in norm of its projection by exactly the smooth test approximation of §3, and $\|\mathcal P_b GA\|\to0$. In the Dirichlet case the exterior cost is zero for all sufficiently small $h$. This proves the asserted recovery and by polarization all bilinear limits on a fixed smooth span. Use smooth density and a diagonal schedule for general domain elements. For Neumann the density on the cube follows for instance by reflection in its faces and smoothing.

This limiting form concerns a scalar adjoint probe in a Wilson configuration. Its positive constant is an energy in that random medium. No transfer-matrix spectral bound has been inferred from it.
