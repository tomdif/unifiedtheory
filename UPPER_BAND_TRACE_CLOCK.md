# A signed clock from an upper band and the missing tensor polarization

A local Hamiltonian bounded below can generate a negative clock kinetic term in an excited energy sector. Its spatial-gradient energy must also have negative curvature to give a stable clock wave. With three spatial rods, this construction recovers the classical algebra of local normal displacements and has two propagating transverse waves. Their induced metric has insufficient tensor polarization in some direction on every regular background. Four independent normal curvature tensors are the minimum for a metric readout of both helicities in every direction.

## A passive clock on a convex energy shell

Start with an ordinary positive kinetic metric \(G\), potential \(V\) and fixed energy \(E>V\). Eliminating the time interval gives the Jacobi integrand \(F(v)=\sqrt{2(E-V)}\sqrt{v^TGv}\). Write \(l^2=v^TGv\). Its velocity Hessian is

\[
 \frac{\sqrt{2(E-V)}}{l}\left[G-\frac{(Gv)(Gv)^T}{l^2}\right]\succeq0 .
\]

The unique null direction for \(G>0\) is reparametrization along \(v\). A magnetic one-form adds a term linear in velocity. More generally the oriented Maupertuis integrand of a smooth strictly convex momentum sublevel is its support function, which is convex. Routh elimination of a cyclic clock velocity at fixed clock momentum likewise yields the nonnegative Schur complement of a positive kinetic matrix. These operations cannot supply a negative trace coupled to positive shear. Einstein's thin-sandwich construction starts with a gravitational kinetic form that already has a negative direction. [Baierlein, Sharp and Wheeler](https://doi.org/10.1103/PhysRev.126.1864)

## A local band with a signed energy surface

Let \(F_\delta(z)=(1-\cos(\delta z))/\delta^2\). An ordinary positive hopping \( (1+\cos(\delta p_T))/\delta^2\) on a clock \(T\) has an upper band edge. Its energy measured from the edge is \(-F_\delta(p_T)\). On the fixed-energy surface of this clock and an independent positive wave Hamiltonian \(H_{\rm w}\), the branch nearest \(p_T=0\) has

\[
 p_T=\delta^{-1}\arccos(1-\delta^2 H_{\rm w})
    =\sqrt{2H_{\rm w}}\,[1+\delta^2 H_{\rm w}/12+O(\delta^4 H_{\rm w}^2)] .
\]

This is exact by spectral calculus for \(0\le\delta^2H_{\rm w}\le2\), with the expansion on bounded energy windows as \(\delta\to0\). For an infinite translation clock sharp shell states are generalized states. For finite periodic clocks the two spectra must match to obtain an exact eigenstate. A constant subtraction of the edge energy specifies an excited shell.

First use a periodic spatial chain with fields \(T,X,Y_+,Y_\times\). To each spacing-\(a\) cell attach the positive upper-band terms for \(p_T\) **and** \(D_aT\), and the ordinary positive quadratic momenta and gradients for the other three fields. \(D_a\) is the forward difference divided by \(a\). Use \(\{Q_i,p_j\}=\delta_{ij}/a\). Subtracting \(4/\delta^2\) per unit length gives the local density

\[
 C_{\delta,a}=-F_\delta(p_T)-F_\delta(D_aT)
    +\tfrac12\sum_{I=X,+,\times}(p_I^2+(D_a Q_I)^2).
\]

The two clock terms are bounded positive operators before the subtraction, even though their arguments do not commute. At fixed finite mesh the true unitary evolution after this constant phase removal converges on Schwartz inputs for bounded time to the evolution with the negative quadratic clock. In fact \(|F_\delta(z)-z^2/2|\le\delta^2 |z|^4/24\). Duhamel's formula bounds the state error by \(\delta^2 a/24\) times the time integral of the sum of fourth-power momentum and gradient norms of the quadratic evolution. A finite-dimensional quadratic evolution preserves Schwartz space and bounds these norms on compact time intervals. This argument also applies with a fixed smooth lapse at fixed mesh. It gives no bound uniform in the number of oscillators.

For the spatial continuum bracket keep \(\delta>0\) first. With local densities \(\sum_A[f_A(p_A)+g_A(Q'_A)]\), the exact finite-mesh canonical bracket of two separately weighted energies is

\[
 \sum_{i,A}(N_iM_{i+1}-M_iN_{i+1})
         f_A'(p_{A,i+1})g_A'((D_aQ_A)_i).
\]

On smooth fields it tends to \(\int(NM'-MN')[\sum_I p_I Q'_I+\sin(\delta p_T)\sin(\delta T')/\delta^2]\). As \(\delta\to0\) the bracket generates the full spatial displacement \(D[\xi]=\int \xi\sum_A p_A Q_A'\), including displacement of the clock. The positive rod may wind once around a compact target. Imposing \(C=D=0\) and fixing \(T=-\tau,X=\ell x,\ \ell>0\) gives the exact continuum physical density

\[
 p_T=\sqrt{\ell^2+|p_Y|^2+|Y'|^2+(p_Y\cdot Y')^2/\ell^2}.
\]

This follows directly by solving \(p_X=-p_Y\cdot Y'/\ell\). Both transverse fields remain in the evolution. The constraints are a restriction on initial data and a choice of local generators. The laboratory ground state has no reason to select this energy surface.

## Three spatial directions and a geometric two-clock bracket

Take six real coordinates \(X^\mu,\ \mu=0,\ldots,5\), with \(T=X^0\), and write \(\eta=\operatorname{diag}(-1,1,1,1,1,1)\). For each triple of columns of \(J_i^\mu=\partial_i X^\mu\), let \(b_{\mu\nu\rho}\) be its signed \(3\times3\) minor. Build a positive finite-cell Hamiltonian as follows.

- Use the upper band for \(p_T\) and each minor containing the clock column, evaluated with local spatial differences.
- Use \(p_\mu^2/2\) for the five spatial momenta and \(b_{\mu\nu\rho}^2/2\) for the purely spatial minors.

After subtracting the individual upper-edge constants and expanding on bounded smooth jets, Cauchy–Binet gives

\[
 C=\tfrac12(p_\mu\eta^{\mu\nu}p_\nu+\det q),\qquad
 q_{ij}=\partial_iX^\mu\eta_{\mu\nu}\partial_jX^\nu,\qquad
 D_i=p_\mu\partial_iX^\mu.
\]

Here the relative gains and the choice of minors are specified features of the Hamiltonian. The classical approximation is \(O(\delta^2)\) at fixed bounded momenta and gradients, plus the spatial discretization error. For smooth lapses the continuum Poisson bracket holds off shell,

\[
 \{C[N],C[M]\}
 =D\!\left[\operatorname{cof}(q)^{ij}
       (N\partial_jM-M\partial_jN)\right].
\]

In these conventions \(C\) has density weight two and \(N,M\) are densitized lapses. Differentiate \(\det q/2\) with respect to \(\partial_jX^\mu\) to get \(\operatorname{cof}(q)^{ji}\eta_{\mu\nu}\partial_iX^\nu\). Its contraction with \(\partial C/\partial p_\mu\) gives precisely the displayed shift. On spacelike slices this cofactor is \((\det q)q^{-1}\). The tangential generators act by ordinary spatial relabeling, giving the other classical brackets. The quadratic one-dimensional finite-time operator estimate above does not establish a quantum continuum limit of this three-dimensional determinant Hamiltonian.

The planar solution \(X^i=x^i,\ p_T=1,\ T=-t\), with the other background fields and momenta zero, satisfies the continuum constraints at unit densitized lapse. The two normal fields then obey \(\ddot Y_A=\Delta Y_A\) to first order. More generally on a regular timelike worldvolume the six scalars and four first-class constraints leave two local propagating configuration variables. These are the normal waves of a relativistic three-brane. On the plane, \(q_{ij}\) first changes quadratically in their gradients. [Canonical relativistic brane constraints](https://doi.org/10.1103/PhysRevD.70.106004)

## A sharp polarization test on curved embeddings

At a point on a smooth timelike worldvolume, normal displacement \(y_A\) changes its induced spacetime metric by \(-2\sum_A b^A_{\mu\nu}y_A\), where \(b^A_{\mu\nu}\) is the second fundamental form with a consistent choice of normal signs. Tangential displacements give a Lie derivative. In a local inertial frame the spatial screen projection of the leading geometric-optics perturbation kills a pure gauge perturbation \(k_{(\mu}\xi_{\nu)}\). Thus its two tensor polarizations in propagation direction \(n\) are the transverse-traceless projection \(P_n\) of the spatial matrices \(b^A_{ij}\). Their isotropic traces have no effect.

Let \(W\) span these traceless matrices inside the five-dimensional space \(S_0\) of real symmetric traceless \(3\times3\) matrices. The map \(P_n:W\to {\rm TT}(n)\) is onto for every \(n\) **if and only if \(W^\perp\) contains no nonzero singular matrix**. Indeed failure of surjectivity is equivalent to a nonzero \(B\in{\rm TT}(n)\cap W^\perp\). A nonzero \(B\in S_0\) is TT for some direction exactly when it has a kernel. If \(\dim W\le3\), the complement contains a real two-plane. The determinant is odd on its unit circle. Continuity forces a zero. Therefore even three independent normal curvature tensors fail somewhere.

Four suffice for this pointwise readout. Choose \(W^\perp=\operatorname{span}\{\operatorname{diag}(1,1,-2)/\sqrt6\}\) and call its unit generator \(B\). On any TT screen the smaller singular value of the projection from \(W\) is \(\sqrt{1-\|P_n B\|^2}\). The largest possible \(\|P_n B\|^2\) is \((\lambda_{\max}(B)-\lambda_{\min}(B))^2/2=3/4\). Indeed it is half the squared eigenvalue gap of a two-plane compression, maximized on a plane containing extreme eigenvectors. Every direction therefore has smaller singular value at least \(1/2\), attained for a suitable direction. Realizing such a four-normal family by a selected embedding and removing the additional normal waves require independent dynamics.

The six-coordinate upper-band model has only two physical normals, so it fails the metric test on every background, even with its correct deformation bracket and two propagating waves.

## Local quantum constraints on the chain

There is a separate obstruction already in the one-dimensional continuum band at fixed canonical Fock quantization. Normal-order the circle modes and omit zero-mode excitations in testing the vacuum. For each species let \(L_m,\bar L_m\) be the ordinary commuting chiral oscillator stress modes, each with central charge one. Use \(s_A=-1\) for the top-band clock and \(+1\) for the other three fields. Positive-norm canonical oscillators give

\[
 C_m=\sum_A s_A(L_m^A+\bar L_{-m}^A),\qquad
 D_m=\sum_A (L_m^A-\bar L_{-m}^A).
\]

The equal-time \(C,C\) bracket has cancellation between chiral central terms. In the mixed bracket they add with the sign \(s_A\),

\[
 [C_m,D_{-m}]=2m C_0+\frac{m^3-m}{3}I .
\]

For a normalized vector on a common product domain, suppose all \(C_{\pm m}\) and \(D_{\pm m}\) have norms on that vector at most \(\epsilon\), for \(m=2,3\). The two expectation bounds give \(|4\langle C_0\rangle+2|\le2\epsilon^2\) and \(|6\langle C_0\rangle+8|\le2\epsilon^2\). Eliminating \(\langle C_0\rangle\) proves \(\epsilon\ge1\). A shift of the normal-ordering constant merely changes the term linear in \(m\). Thus this quantization has no common zero of these four real-mode pairs, even in an approximate sequence in their common domain. It is an obstruction for this Fock representation with unmodified generators. It does not show that a bare, unsmeared lattice commutator converges in norm under a simultaneous ultraviolet and band limit. [Cangemi, Jackiw and Zwiebach on the sign of the clock central term](https://arxiv.org/abs/hep-th/9505161)

The executable uses independent canonical gradients of every positive or upper-band minor on a deformed three-torus. Refining from \(8^3\) to \(32^3\) sites and reducing \(\delta\) from \(0.3\) to \(0.075\) gives a difference from the geometrical cofactor shift of \(0.00204\) to \(0.000194\), with the shift about \(51.03\) on the final grid. It also checks the clock/rod reduction, computes the anomalous vacuum matrix elements from normalized two-particle vectors, and verifies the two- and four-normal polarization tests. [Executable verification](scripts/tensor_upper_band_trace_clock.py)
