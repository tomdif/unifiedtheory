# A real density potential and its positive oscillator partner

Consider one gapped four-component Dirac cone \(D=v\alpha\cdot k+\beta M+hT\), where the Hermitian \(M,T\) act on flavor, \(h\) is a real external potential, and \(v>0\) is fixed. Use \(\hbar=1\), \(W=\operatorname{tr}_{\rm flavor}T^2\), and write the action as \(\int[F_s|\nabla h|^2+F_t|\partial_\tau h|^2]\). With \(L=\log(\Lambda/\kappa)\), where \(\kappa\) is a fixed positive reference scale, the leading coefficients are

| Positive Hilbert-space sector | \(F_s/L\) | \(F_t/L\) |
|---|---:|---:|
| Filled four-component Dirac sea | \(-W/(12\pi^2v)\) | \(0\) |
| Eight real oscillators with stiffness \(D_{\mathbb R}^2\) | \(+W/(6\pi^2v)\) | \(+W/(4\pi^2v^3)\) |
| Four complex scalar oscillators coupled to conserved charge | \(-W/(12\pi^2v)\) | \(0\) |

The third row compares a common mass commuting with \(T\), retaining the same homogeneous oscillator frequencies as the second row. For a naive three-dimensional sine lattice all entries acquire a factor of eight. Hessian coefficients are twice the displayed action coefficients. The derivative expansion is at small frequency and wave vector with a nonzero mass gap before the large-cutoff limit. [Lattice and finite-volume checks](scripts/tensor_dirac_density_gradient.py)

## Derivation

For one mass eigenvalue set \(n(k)=(vk,m)/E_k\), \(E_k=\sqrt{v^2|k|^2+m^2}\). The trace for a filled-to-empty transition at transferred momentum \(q\) is \(1-n(k)\cdot n(k+q)=\tfrac12q_i^2|\partial_i n|^2+o(q_i^2)\) for \(q\) on axis \(i\). Second-order energy perturbation contributes the negative squared matrix element divided by \(E_k+E_{k+q}\). This yields \(F_s=-W\int |\partial_i n|^2/(4E_k)\,d^3k/(2\pi)^3\). In the ultraviolet its integrand is \(-(1-\hat k_i^2)W/(4v|k|^3)\). Finite mass matrices change only lower ultraviolet orders in this gradient coefficient. The negative sign refers to the energy of the matter ground state in an externally prescribed real potential.

If \(M,T\) commute, a uniform \(hT\) preserves the filled space below threshold and all homogeneous transitions vanish. For \(M,T\) noncommuting the spin trace for \(i\to j\) at zero momentum is \(1-(v^2k^2+m_i m_j)/(E_iE_j)=O(k^{-2})\). The temporal action weight adds \((E_i+E_j)^{-3}\) and the integral converges. For \(M=m\sigma_z,\ T=\sigma_x,\ m\ne0\), both allowed transitions have \(1-n_i\cdot n_j=2m^2/E^2\). The exact continuum answer is \(F_t=W/(24\pi^2v^3)\). This limit presumes a fixed nonzero gap during the low-frequency expansion.

For the squared-Dirac oscillator construction the exact static energy is \(\operatorname{Tr}|D|=-2E_{\rm sea}+\operatorname{Tr}D\), and the trace is at most linear in \(h\). Thus its spatial response is minus twice the first row, also on a finite lattice. At homogeneous \(h\) with commuting mass and charge each real oscillator has frequency \(|\pm E_k+t h|\), for an eigenvalue \(t\) of \(T\). Its instantaneous vacuum changes its width. Its two-quanta transition gives \(F_t=t^2/(16 E_k^3)\) per real oscillator. Summing the eight real modes and integrating gives the positive logarithm in the table. For noncommuting fixed \(M,T\), the leading projector and frequency in either sign band are the same as at zero mass; mass insertions are down by at least one power of \(|k|\) in this temporal coefficient. [Positive static oscillator construction](DIRAC_SQUARED_OSCILLATOR_VACUUM.md)

With commuting mass and charge, pair the real oscillators instead into four complex scalars and add \(th_x(Q_1P_2-Q_2P_1)_x\) to each equal-frequency pair. For weak uniform \(h\) their frequencies are again \(E_k\pm th\). The total charge annihilates the vacuum, so its homogeneous temporal response vanishes. Completing the local momentum square gives a positive oscillator Hamiltonian for \(\|th\|_\infty<m\). For a spatially varying potential the scalar charge creates a particle–antiparticle pair with squared matrix element \(t^2(E_{k+q}-E_k)^2/(4E_kE_{k+q})\). The gradient coefficient is therefore \(-t^2\int(\partial_i E_k)^2/(8E_k^3)\,d^3k/(2\pi)^3=-t^2L/(48\pi^2v)+O(1)\) per complex species. This explicit alternative shows how two positive local microscopic models with the same homogeneous spectra have opposite spatial responses.

## Scope of passive tuning

With nonnegative weights \(B,F\) for the squared-register and sea, the static logarithm is proportional to \(2B-F\). A positive static logarithm in this family requires \(B>0\). Its temporal logarithm is positive and \(F_t/F_s\ge3/(2v^2)\) at leading log. Scaling the density couplings as \(1/\sqrt L\) gives finite contributions in the same ratio. The limiting squared propagation speed attributable to these terms alone is at most \(2v^2/3\). A conserved homogeneous charge annihilating the vacuum in any sector affine in \(h\) has zero uniform Hessian and nonpositive second-order static response at every momentum, by the same energy-denominator sign.

Additional Hamiltonian couplings can tune the static coefficient. A positive oscillator stiffness \(\Omega^2+\lambda|\nabla h|^2\) contributes positive gradient energy already in its zero-point expectation, with zero response to time-dependent homogeneous \(h\). It adds a spatial contact directly. Another example places an oscillator \(Y_b\) on each undirected nearest-neighbor bond with
\[
 H_b=\frac{P_b^2}{2J}+\frac{\kappa}{2}
       \big[(Y_b-g h_x)^2+(Y_b-g h_y)^2\big].
\]
Completing the square leaves \(\kappa g^2(h_x-h_y)^2/4\) and an oscillator of frequency \(\Omega=\sqrt{2\kappa/J}\) centered at \(g(h_x+h_y)/2\). Its low-frequency coefficients per physical volume on the cubic lattice are \(F_s=\kappa g^2/(4a)\) and \(F_t=3Jg^2/(2a^3)\). Compensating a logarithm in space with bounded temporal inertia by this specific mechanism requires \(a\Omega\) to grow at least as \(\sqrt L\). The model contains added bond stiffness and supplies no proof of a common finite propagation speed for the coupled geometry.

The eight-cone lattice test measured logarithmic slopes \(-0.06754886\) for the sea's spatial response, \(0.20264898\) for the squared register's temporal response, and \(-0.01688662\) for one charged complex scalar's spatial response. Their predicted values are \(-0.06754746,\ 0.20264237,\ -0.01688686\). Exact diagonalization with a finite spatial cosine gave energy shifts \(-0.01248019\) and \(+0.02496037\) for the sea and squared register. [Reproduction script](scripts/tensor_dirac_density_gradient.py)

## The connected anisotropic flavor model

In the four-flavor model with \(T=tX_2\) and principal velocities \(V_x=cI+dX_1,\ V_y=cI-dX_1,\ V_z=c_zI\), assume \(c>d>0,\ c_z>0\). Here \(X_1,X_2\) flip different flavor bits. The anisotropic static response at fixed finite heavy scale \(M\) has the log coefficient
\[
 [(\partial_z h)^2]\,E_{\rm sea}
   =-\frac{t^2c_z}{3\pi^2(c^2-d^2)}\log(\Lambda/M)+O(1).
\]
Indeed each common eigenspace of \(X_1,X_2\) supplies one four-component massless principal cone with velocities \((c\pm d,c\mp d,c_z)\) and density eigenvalue \(\pm t\). On changing variables to its energy momentum \(k'=Vk\), the single-cone spatial log coefficient is \(-t^2v_z^2/(12\pi^2|\det V|)\). The angular dependence of a transformed UV cutoff affects only its finite part. Sum the four equal contributions. The real external potential acts at fixed velocities of the microscopic orbitals; the low particles can nevertheless acquire a shear via their changing flavor projections. [Connected microscopic model](ISOLATED_MATTER_SHEAR.md)

To include the noncommuting mass and flavor mixing, take \(p=rn,\ |n|=1\), and denote the rest matrix by \(B\). The exact response of an occupied state of \(H(p-q e_z/2)\) into an empty state of \(H(p+q e_z/2)\) has a factor \(r^{-1}\) times an analytic function of \(B/r,q/r\) at large radius. This follows by integrating the two resolvents on disjoint sign-band contours of \(H/r\); the energy denominator is \(1/(w-z)\) on these contours. The principal gap is uniform on the sphere because the three speeds of each cone are bounded below. The contours and the bounds on all fixed-order Taylor derivatives can therefore be chosen uniformly, including degeneracies *within* the occupied or empty sectors. Average both signs of \(q\) and subtract the value at \(q=0\). The resulting \(q^2\) coefficient at momentum \(p\) differs from the massless principal result by \(O(\|B\|/r^4+q^2/r^5)\), integrable at large radius in three dimensions.

This specific model improves the bound to \(O((\|B\|^2+q^2)/r^5)\). With \(\alpha_i=\tau_x\otimes\sigma_i,\ \beta=\tau_z\otimes I\), use \(U=(\tau_x\otimes I)\otimes Z_2\), where \(Z_2\) multiplies a flavor state by the sign of its second bit. It preserves each hopping matrix, sends \(B=\beta M_f+yY\) to \(-B\) and sends \(T\) to \(-T\). The two-insertion susceptibility is consequently even under simultaneous reversal of the entire rest matrix for every \(p,q\).

At \(m=1,\ M=8,\ y=0.3M,\ c=0.8,\ d=0.3,\ t=1\), take \(c_z^2=c^2+2md^2(m+M)/[(m+M)^2-y^2]\). Full 16-component eigensystem sums integrated over 22 polar and 64 azimuthal nodes give shell derivatives per \(d\log r\) of \(-0.041192708,-0.048502652,-0.049852313,-0.049939135\) at \(r/M=3,8,32,128\), respectively, with fixed \(q=0.6\). Halving \(q\) at the last radius gives \(-0.049939139\); the analytic limiting slope is \(-0.049944934\). The calculation subtracts the exact homogeneous response on each shell, with its actual mixed-band eigenvectors. [Finite-transfer shell check](scripts/tensor_dirac_density_gradient.py)
