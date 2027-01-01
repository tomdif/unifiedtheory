# Quantum evolution between spatially varying clock cuts

On a flat spacetime with spatial torus $(\mathbb R/2\pi\mathbb Z)^3$, two smooth local lapse histories can end on different spacelike graphs, with different spatial labels on each. The endpoint vacuum prescription controls whether classical free wave evolution between them has a unitary implementation. Fixed-coordinate, intrinsic-metric, and curvature-corrected prescriptions have different ultraviolet behavior even for a sinusoidal normal displacement. This extends the repository's earlier tests of spatial relabeling and classical graph readouts. [Earlier spatial-shear test](SPATIAL_METRIC_VACUUM.md) · [Earlier graph readouts](scripts/tensor_clock_spectral_response.py) · [Torre and Varadarajan on functional evolution](https://arxiv.org/abs/hep-th/9811222)

## 1. An exactly soluble normal displacement

Take $t=f(x)=A\sin x^1$, $0<|A|<1$, retaining the original spatial labels. A constant added to $f$ permits an everywhere forward deformation and changes only an input phase. An incoming normalized massless wave with $\boldsymbol k\ne0$, $p=|\boldsymbol k|$, has graph field proportional to $u=e^{i\boldsymbol k\cdot x-ip f}$ and canonical momentum density $-i(p-\boldsymbol k\cdot\nabla f)u$ relative to $dx$. For the original flat vacuum prescription, put $\boldsymbol j=\boldsymbol k+n e_1$, $c=k_1/p$, $x=n/p$ and $r=\sqrt{1+2cx+x^2}$. The opposite-frequency coefficient obeys
\[
 |\beta_{\boldsymbol j\boldsymbol k}|^2=
 \frac{(r-1-cx)^2}{4r}J_n(Ap)^2 .
\]
Here the opposite-frequency wave at harmonic $\boldsymbol j$ is conjugate to the positive mode at $-\boldsymbol j$. Integrating $\nabla f\,e^{-ipf}=(i/p)\nabla e^{-ipf}$ by parts gives the numerator $|\boldsymbol j|p-\boldsymbol j\cdot\boldsymbol k$ before normalization.

The probabilities $J_n(Ap)^2$ have characteristic function $J_0(2Ap\sin(t/(2p)))$ for $n/p$. They converge weakly to the law of $A\cos\theta$ for uniform $\theta$. Their second moment for $n/p$ is exactly $A^2/2$. The prefactor is bounded by $r\le1+|x|$, so the column norm squared converges. It has a strictly positive limit on every closed angular wedge away from $c=\pm1$. Summing incoming modes up to $\Lambda$ gives $\Theta(\Lambda^3)$ particles. A simultaneous output cutoff retains that order by restricting inputs to an interior fraction of the ball and $n/p$ to a bounded interval of nonzero probability away from zero. The angle-averaged column limit for small tilt is $A^4/80+O(A^6)$: the leading integrand is $(1-c^2)^2(A\cos\theta)^4/16$. Taking the derivative first at fixed cutoff gives squared norm of order $\Lambda$ for an infinitesimal displacement.

The fixed-axis tensor readout detects this divergence. With $z=\hat k\cdot\hat j$, the two TT polarization projectors have overlap $(1+6z^2+z^4)/4\ge1/4$. Choose a common transverse axis; the plus and cross overlaps are $(1+z^2)/2$ and $z$. Projecting both incoming and outgoing channels onto the flat TT detectors leaves the divergent sum. The true graph divergence constraints also involve the time derivative of the field.

## 2. Intrinsic metric and extrinsic curvature in three dimensions

Let $\Sigma$ be any smooth periodic spacelike graph, $g$ its induced metric and $K_{ij}=f_{,ij}/\sqrt{1-|\nabla f|^2}$ its second fundamental form. Use field $\phi$ and future normal derivative $\pi$ with measure $dV_g$. Put $\Omega=\sqrt{-\Delta_g}$, giving its constant eigenfunction any fixed positive reference frequency. This finite-dimensional zero-mode convention does not affect ultraviolet summability. Consider the intrinsic oscillator for $(\phi,\pi+B\phi)$ with $B$ real self-adjoint on $L^2(dV_g)$. Its momentum shift is canonical.

For an incident spatial unit direction $n$, the restricted phase is $\Phi=n\cdot x-f(x)$, $\lambda=|d\Phi|_g=(1-n\cdot\nabla f)/\sqrt{1-|\nabla f|^2}$, and $v=\nabla_g\Phi/\lambda$. The relative normal momentum of $U_p=e^{ip\Phi}$ is $-ip\lambda$. Smooth spacelikeness gives a uniform positive lower bound for $\lambda$ in all directions. The Gauss formula for the restriction of the ambient affine phase gives
\[
 \nabla_i\nabla_j\Phi=-\lambda K_{ij},\qquad
 \operatorname{div}_g v=-\operatorname{tr}_g K+K(v,v).
\]
The opposite-frequency norm squared in this input column, summed over the complete output basis, is exactly
\[
 {\cal N}_{\boldsymbol k}=
 \frac{1}{4p V_0}\left\|\Omega^{-1/2}
       [(\Omega-p\lambda)U_p-i B U_p]\right\|_{L^2(dV_g)}^2,\qquad V_0=(2\pi)^3 .
\]
The Laplace–Beltrami square root has principal symbol $|\zeta|_g$ and zero subprincipal symbol on half-densities. Transport of a scalar amplitude with measure $dV_g$ gives
\[
 \Omega U_p=U_p\left[p\lambda+\frac{1}{2i}\operatorname{div}_g v+O(p^{-1})\right].
\]
Squaring the expansion, including its leading transport term $v\cdot\nabla/i$ on a variable amplitude, recovers the coefficient $-i\Delta_g\Phi$ of $p$ in $-\Delta_gU_p$. Compactness and the uniform lower bound on $\lambda$ give the symbol expansion in finitely many charts with uniform smooth amplitude remainders. Away from the oscillatory covectors nonstationary phase gives arbitrary inverse powers. Applying $\Omega^{-1/2}$ multiplies the leading amplitude by $(p\lambda)^{-1/2}$.

For $B=0$ this proves
\[
 {\cal N}_{\boldsymbol k}=\frac{1}{16p^2 V_0}
 \int_\Sigma\frac{[\operatorname{tr}_g K-K(v,v)]^2}{\lambda}\,dV_g+O(p^{-3}).
\]
The sum grows linearly with $\Lambda$ on every nonplanar smooth periodic graph. Varying $n$ covers the unit sphere in the local graph frame by aberration. A symmetric $K$ for which $\operatorname{tr} K-K(v,v)$ vanishes in every direction is zero. Nonvanishing $K$ on an open patch gives a strictly positive coefficient on a cone of incident directions. A pointwise scalar correction could cancel the term in every direction only if $K$ were proportional to $g$. Codazzi makes that factor constant on a totally umbilic three-dimensional hypersurface in flat spacetime. At the extrema of a periodic graph its Hessian has opposite semidefinite signs, forcing that constant to vanish.

A geometric polarization that implements the finite displacement is
\[
 B_\Sigma=\tfrac12\left[\operatorname{tr}_g K-
      \Omega^{-1}\big(-\nabla_i(K^{ij}\nabla_j)\big)\Omega^{-1}\right].
\]
The middle operator is in divergence form. The full expression is bounded, real and self-adjoint. Its principal symbol is $(\operatorname{tr}_g K-K(\hat\zeta,\hat\zeta))/2$. This cancels the entire order-zero coefficient in the square brackets defining $\mathcal N_{\boldsymbol k}$. The symbol estimate now gives $\mathcal N_{\boldsymbol k}=O(p^{-4})$ uniformly. Its sum converges in three dimensions. Cauchy evolution between smooth spacelike compact surfaces gives a bounded symplectic isomorphism on $H^{1/2}\oplus H^{-1/2}$. Square summability of the negative-frequency coefficients supplies an implementer between the inertial and this graph's Fock representations.

Using one implementer for each graph relative to the inertial surface gives compatible finite-map composition between any pair of cuts. Each implementer has phase freedom. A spatial relabeling pulls back $g,K,dV_g$ and conjugates $\Omega,B_\Sigma$, giving an isometry of the corresponding one-particle spaces. This finite-order geometric prescription uses the surface itself. It is an instance of the adiabatic-state approach to free fields. Finite particle number alone does not imply finite energy or a renormalized local stress tensor. [Junker and Schrohe on adiabatic vacua](https://arxiv.org/abs/math-ph/0109010) · [Gérard and Wrochna on the pseudodifferential construction](https://arxiv.org/abs/1209.2604)

## 3. The two-lapse commutator and the spatial shift

At the planar reference surface one can adjust the lower-order terms of the momentum shift so that its first variation is exactly
\[
 \dot B_f=\big([\Omega,[\Omega,M_f]]+M_{\Delta f}\big)/2 ,
\]
with $M_f$ multiplication by the lapse. This agrees with the order-zero directional symbol above. Between nonzero $j,k$, where $r=j-k$, $s=|j|$, $p=|k|$, it has coefficient $\tfrac12[(s-p)^2-|r|^2]\hat f(r)=-(sp-j\cdot k)\hat f(r)$. It cancels every opposite-frequency matrix element of the infinitesimal displacement at the plane, apart from any finite-dimensional zero-mode convention. For the geometric $B_\Sigma$ above, the remaining numerator in that calculation is
\[
 -\frac{d[(s-p)^2+d]}{2sp}\hat f(r),\qquad d=sp-j\cdot k ,
\]
before division by $2\sqrt{sp}$. Indeed its first variation contributes $-\tfrac12[|r|^2-(j\cdot r)(k\cdot r)/(sp)]\hat f(r)$ to the uncorrected numerator $d\hat f(r)$. At fixed transfer the corrected opposite-frequency amplitude is $O(p^{-3})$; smooth $f$ controls large transfers.

With exact infinitesimal cancellation, the one-particle normal generator on the plane is $h_f=\Omega^{1/2}M_f\Omega^{1/2}$. This follows by taking the positive-frequency part of the varied graph field and its corrected momentum. The commutator of **two frozen generators in one fiber** can now be tested against the spatial action on one-particle half-densities. For Fourier lapse components $e^{iu\cdot x},e^{iv\cdot x}$, from input $k$ to output $k+u+v$ the coefficients to compare, up to common orientation, are
\[
 \sqrt{|k|\,|k+u+v|}\,(|k+v|-|k+u|),
 \qquad (v-u)\cdot\big(k+(u+v)/2\big).
\]
The second expression follows by taking the Lie derivative along $f\nabla g-g\nabla f$ on a half-density. At $k=(2,1,0)$, $u=(1,0,0)$ and $v=(0,1,0)$ the values are $-0.94793905$ and $-1$. Positive smooth real lapses $1+\delta\cos x^1,1+\delta\cos x^2$, with $0<\delta<1$, isolate the discrepancy multiplied by $\delta^2/4$ in the sum Fourier channel. The tested matrix element changes momentum, so an additive central term cannot repair it. A hypersurface bracket also differentiates the spatial identification and the second normal generator at the displaced surface. This calculation identifies an omission in a fixed-fiber test; it does not establish a refoliation anomaly of the free solution algebra.

## 4. Reading the momentum shift from a local lattice vacuum

The momentum correction at a flat cut can itself be measured from microscopic dynamics. Take the positive nearest-neighbor harmonic Hamiltonian on a periodic spatial lattice, with differences $D_i$ and one copy per wave component. A positive local lapse multiplies the onsite kinetic energies by a diagonal matrix $F$ and the spring energies by their bond midpoint values $F_{b,i}$. With optional onsite mass $\mu$, put
\[
 K_f=\sum_i D_i^\dagger F_{b,i}D_i+\mu^2 F,\qquad
 \Omega_a^2=K_1 .
\]
The actual pulse has $\dot q=Fp$, $\dot p=-K_fq$. In the unpulsed vacuum the symmetrized covariances are $C_{qq}=\hbar\Omega_a^{-1}/2$, $C_{pp}=\hbar\Omega_a/2$, $C_{pq}=0$. Taking a finite positive $\mu$ removes the zero-mode ambiguity if necessary. The unique linear momentum adjustment which cancels the new mixed covariance is $B=-C_{pq}C_{qq}^{-1}$. Differentiating the pulsed covariances at zero time gives the exact measured operator
\[
 \dot B_f^{\rm meas}=K_f-\Omega_a F\Omega_a .
\]
In particular, the nonlocal part comes from the ground-state covariance of a local Hamiltonian. The result is independent of the value of fixed positive $\hbar$. For a lapse Fourier component $r$ sampled at bond midpoints, $j=k+r$, set $d_i(k)=2\sin(a k_i/2)/a$, appending the constant component $\mu$ if present. The measured entry per $\hat f(r)$ is
\[
 d(j)\cdot d(k)-|d(j)|\,|d(k)|
    =-\tfrac12\big[|d(j)-d(k)|^2-(|d(j)|-|d(k)|)^2\big].
\]
First sending $a\to0$ at fixed nonzero momenta gives the full plane-cut expression above for a massless field. In the mesoscopic limit $p=|k|\to\infty$, $ap\to0$ at fixed transfer $r$, it tends to $-[|r|^2-(\hat k\cdot r)^2]/2$ along a fixed incoming direction. This is precisely the Fourier reading of $(\operatorname{tr}K-K(v,v))/2$ for the infinitesimal graph. An arithmetic average of the two site lapse values on a bond inserts $\cos(a r_i/2)$ in that spring term, changing the result by at most $O(a^2p^2|r|^2)$ in this joint limit.

The executable check evolves all position and momentum covariances on a finite local oscillator array in both time directions and measures the change in regression. The nonzero-mode signal per lapse Fourier component was $-0.115968231$, matching the independently calculated spring expression to the displayed precision. For $r=(1,-1,1)$ and $k\parallel(3,4,0)$ the massless joint-limit target is $-1.48$; the reads at $p=160,640$ were $-1.48006,-1.48035$. These limits retain wavelengths long relative to the lattice spacing.

The two local pulse generators also test the missing term in the frozen commutator. Their commutator on the field acts by the difference of $F_gK_f$ and $F_fK_g$, up to orientation. For the Fourier channel and sign above the coefficient is $[d(k+v)-d(k+u)]\cdot d(k)$. Since $|u|=|v|$, the shift in that channel preserves volume and its scalar and half-density actions coincide. The local result approaches $-1$ with values $-0.93965,-0.98478,-0.99619,-0.99905$ on $32,64,128,256$ sites per spatial axis. This demonstrates why discarding the changing covariance while composing two vacuum-preserving one-particle generators gives the wrong answer. The exact lattice computation uses ordinary spring oscillators; identifying these pulse and covariance observables in a constrained spin-two sector would be an additional microscopic result.

## Numerical checks and gravitational interpretation

At $A=0.35$ and a transverse incident direction the Bessel column at $p=128$ gives $0.000319227$ against the fixed-coordinate ultraviolet limit $0.000319077$. In proper arclength $s$ the sinusoidal graph is intrinsically flat. The equally valid symmetrized correction $B=(\kappa P_\perp+P_\perp\kappa)/4$, with $\kappa=f''/(1-f'^2)^{3/2}$ and $P_\perp=(-\Delta_\perp)/(-\Delta_\Sigma)$, gives $p^4\mathcal N_{\boldsymbol k}=1.8590\times10^{-5}$ at $p=128$. Before correction $p^2\mathcal N_{\boldsymbol k}=0.0038280$. A separate graph $f=0.22\sin x+0.14\cos y$ tests the full divergence-form formula by diagonalizing the weighted Laplacian on its nonflat induced metric. At $p=32$ the intrinsic value is $p^2\mathcal N_{\boldsymbol k}=0.00212338$ against the analytic limit $0.002125$. After correction $p^4\mathcal N_{\boldsymbol k}=9.43\times10^{-6}$. [Bessel, Fourier, curved-Laplacian and bracket checks](scripts/tensor_graph_vacuum_transport.py)

Unconstrained Cartesian wave components inherit the construction by direct sum. Incoming inertial gravitational waves can be restricted to TT solutions and read on the graph with their transported divergence constraints. A microscopic theory would have to produce the surface frequency and the direction-dependent extrinsic-curvature correction from its own vacuum. The present calculation uses classical embeddings and free propagation. The common differentiable domain and phases of nonlinear gravitational generators, the dynamical inverse metric, and an intrinsic construction of the interacting two-polarization quantum sector remain open.
