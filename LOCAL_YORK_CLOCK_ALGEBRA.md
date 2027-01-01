# What two independently varied volume clocks generate

The spatially resolved version of the [vacuum volume generator](YORK_VACUUM_VOLUME_DYNAMICS.md) passes the classical test of changing two local clocks in opposite orders. It works with spatially varying mean curvature and retains the longitudinal metric momenta. A compact data set cut from a locally flat spacetime already distinguishes true local clock evolution from using only the equal-time Poisson bracket.

## Moving the clock profile

On a closed slice use a full tracefree conformal cotangent \((q,p)\), with its trace redundancy removed or treated at zero charge. Introduce scalar clock field \(T(x)\) and density \(P_T(x)\). Denote the conformal vacuum volume density by \(V_x(q,p,T)\) and put \(H_f=(4/3)\int f V_x\). The graph of the scalar constraint in these variables is \(C'[f]=P_T[f]+H_f=0\), where the scalar relaxation has a smooth positive solution. In a canonical density chart the generator of a coordinate shift \(w\) is \(D[w]=\int p^{ij}{\cal L}_w q_{ij}+P_T w^i\partial_iT\). The tracefree condition removes the conformal trace term in this expression. Only after constructing the generators does one impose the spatial constraint. Projecting away the longitudinal components of \(p\) at the outset would lose the clock contribution. [Material source in the momentum constraint](LOCAL_YORK_VOLUME_PHASE.md)

For smearing profiles \(f,h\) fixed under functional variations define \(N_f,N_h\) by
\[
 (-\Delta_g+|K|^2)N_f=f,\qquad
 \zeta^i=g^{ij}(N_f\partial_jN_h-N_h\partial_jN_f).
\]
The operator is invertible on a compact connected slice whenever \(K_{ij}\) is not identically zero. Here \(|K|^2=s\phi^{-12}+T^2/3\) and each lapse comes directly from the vacuum size susceptibility. From the differentiated readout and self-adjointness of the lapse operator,
\[
 \delta_h H_f-\delta_f H_h
 =-\tfrac43\int V_x T(N_f h-N_h f)
 =-\tfrac43\int V_x \zeta^i\partial_i T .
\]
These are derivatives in the *clock setting* with the canonical data fixed. The clock curl vanishes on a CMC leaf, even with a nonzero spatial momentum charge.

There is an exact classical bracket identity on the extended product chart,
\[
 \boxed{\ \{C'[f],C'[h]\}=D[\zeta]-C'[\zeta^i\partial_iT]\ } .
\]
To prove it, compare with the ADM scalar constraint expressed in the same canonical coordinates. Its zero graph agrees with \(P_T=-(4/3)V_x\) by the conformal size equation, including off the spatial momentum shell. On that graph \(\{T,C_{\rm ADM}[N]\}=(-\Delta_g+|K|^2)N\). The differentials of \(C'[f]\) and \(C_{\rm ADM}[N_f]\) agree there. They annihilate the same graph tangents and agree on every normal variation of \(P_T\). In differentiating the latter smeared constraint, derivatives of \(N_f\) multiply a vanished scalar constraint. The ADM normal-deformation bracket on the graph therefore gives \(D[\zeta]\). Off the graph the left side is independent of \(P_T\). On the right, the two \(P_T\) terms cancel for every \(P_T\). This proves the displayed identity also off that graph in the local chart. The subtraction is essential. The commutator must preserve the prescribed value of \(T(x)\). A spatial relabeling alone would advect a nonuniform clock. [Canonical comparison and sources](YORK_VACUUM_VOLUME_DYNAMICS.md#the-vacuum-generated-hamiltonian)

Expanding this proof also isolates a numerical test using **only** derivatives of the microscopic limiting functional,
\[
 \{H_f,H_h\}_{q,p}=-2\int \zeta^i q_{ij}\nabla_k p^{jk},\qquad
 \delta_h H_f-\delta_f H_h=-\tfrac43\int V_x\,\zeta^i\partial_iT .
\]
Both relations may be checked on the scalar graph with nonzero spatial charge. Together they yield the vanishing total bracket for physical data. On relational observables the residual is gauge. On bare canonical variables it generates a compensated displacement. The proof uses the known canonical reformulation as an identification; the following tests determine both terms from the volume responses independently of that proof.

## Two exact tests with different outcomes

Use a \(2\pi\)-periodic flat physical metric. For the first data set let \(p^{11}=A\cos(nx),\ p^{12}=p^{21}=A\sin(nx),\ p^{22}=-A\cos(nx)\), all other components zero. With \(T=-\sqrt{3}A\), \(A>0\), the scalar solution is \(\phi=1\) and \(\mu^2=|K|^2=3A^2\). The spatial constraint has a nonzero source. Set \(f=1,\ h=\cos(nx)\). The canonical bracket per coordinate volume is
\[
 -\frac{An^2}{\mu^2(\mu^2+n^2)} ,
\]
while the clock-setting curl is zero. This exercises the nonzero right-hand side.

For the second data set take \(k=1.1+\epsilon\sin(nx),\ T=-k,\ p=k\,\mathrm{diag}(2,-1,-1)/3\). The scalar and spatial constraints both hold, and the physical extrinsic curvature in our convention is \(\mathrm{diag}(-k,0,0)\). The Gauss and Codazzi curvature of this rank-one bending is compatible with a locally flat four-dimensional development. At these data prescribe \(f=k^2,\ h=(n^2+k^2)\sin(nx)\), holding these functions fixed in variations. The two lapses are \(1,\sin(nx)\). The two bracket contributions per unit volume are \(-2\epsilon n^2/3\) and \(+2\epsilon n^2/3\). For \(n=2,\epsilon=0.22\) the independent computation of each term gives magnitude \(0.58666667\). Keeping the first term alone produces a spurious failure even in flat vacuum.

## Spatially varying clocks on genuine waves

The code also tests a curved seed with local clock gradients and independently generated nonzero spatial charge. On a \(15^3\) grid the two derivatives of the volume generator give \(-0.0879559\) and \(-0.12620733\), with an error below \(3.0\times10^{-8}\) against the geometric currents. The source profile, shape and momenta all vary in space.

In the evolution experiment, start with a true wave on a CMC leaf, then set \(T(t,x)=-1.25+t[1+0.31\cos x+0.17\sin y-0.12\cos(x+z)]\). The time advance uses the complete volume Hamiltonian at each new **local** clock setting. The initially transverse momentum acquires the compensating longitudinal component. At the common clock increment \(t=0.1\), a \(17^3\)-cell calculation gives a peak source \(0.03383\) and an uncancelled momentum residual about \(4\times10^{-7}\). The trace of \(K\) determined by differencing adjacent measured spatial metrics agrees with the prescribed \(T(x)\) to \(3.0\times10^{-5}\). All ten components of spacetime Ricci computed from the measured metric have maximum absolute residual \(3.01\times10^{-4}\), down from \(1.73\times10^{-3}\) on \(9^3\) cells. [Executable bracket and evolution tests](scripts/tensor_local_york_bracket.py)

A separate test physically advances the clocks in the order \(f,h,-f,-h\), then compares the final metric to its initial value. Starting on a CMC slice, three unit-winding harmonic rods measured a displacement with maximum component \(0.230255\) per unit clock-loop area. At step size \(0.015\) on \(15^3\) cells their independently inferred shifts matched advection by \(-\zeta\) to \(0.000160\). The metric matched \(-{\cal L}_\zeta g\) to \(0.000211\). On a spatially varying clock profile, the metric shift also includes \(-2N_{\zeta\cdot dT}K\) in this loop orientation. Keeping it gave error \(0.000265\), while a purely tangential shift gave \(0.002661\). Averaging loops of opposite step signs removes the leading odd error. [Material-rod and metric clock loops](scripts/tensor_york_clock_rod_loop.py)

The bracket here is a statement about the smooth classical principal Hamiltonians. At finite Planck constant, projectors for different clock settings carry an additional measurable connection. Its contribution has been computed exactly for a regulated system. Verifying closure on spatial quantum generators in a continuum physical Hilbert space is still open. [Exact finite-quantum band and its clock curvature](YORK_QUANTUM_COMPARISON_BAND.md)
