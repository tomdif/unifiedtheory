# Temporal frames in the local chiral mass coupling

Even with the two spatial frames aligned, the filled fermion vacuum and scalar compensation do not generically select a common time frame. Under the canonical shift coupling a relative shift lowers the total ground energy. A relative lapse can change particle velocities while leaving the full equal-time vacuum state unchanged.

## Canonical scalar and fermion clocks

Let \(d(k)\) be a real odd momentum symbol in three spatial dimensions and \(p=|E d(k)|\) for the shared invertible spatial frame \(E\). The continuum choice is \(d(k)=k\); the centered nearest-neighbor difference has \(d_i(k)=\sin(ak_i)/a\). At each site use the same local mass coupling between the two chiralities. On a homogeneous background the one-particle Hamiltonian is
\[
 h(k)=
 \begin{pmatrix}
 N_A\,\sigma\cdot Ed(k)+b_A\mathbf1 & \mu\mathbf1\\
 \mu\mathbf1 &-N_B\,\sigma\cdot Ed(k)+b_B\mathbf1
 \end{pmatrix},
 \qquad b_X=\beta_X\cdot d(k).
\]
Here \(N_X>0\) is the proper-time lapse and \(\beta_X\) is the shift. At \(N_A=N_B=N\) take \(\mu=Nm\) with \(m>0\). Two real massive scalars accompany each chirality. Their lapse multiplies their entire standard Hamiltonian and their shift couples to the translation current. For a pair of opposite momenta the scalar vacuum has zero momentum. The oscillator frequencies of its circular excitations are \(N_X\sqrt{p^2+m^2}\pm b_X\), and the two real scalars contribute \(N_X\sqrt{p^2+m^2}\) per signed momentum. A shift has no scalar zero-point cost.

Write \(\bar N=(N_A+N_B)/2\), \(\Delta N=(N_A-N_B)/2\), \(\bar b=(b_A+b_B)/2\), \(d_b=(b_A-b_B)/2\). In helicity \(\eta=\pm1\) the two eigenvalues are
\[
 \bar b+\eta\Delta N\,p
 \ \pm\sqrt{\mu^2+(\eta\bar Np+d_b)^2}.
\]
If \(|b_X|<N_X p\) at nonzero \(p\), the two diagonal entries of each helicity matrix have opposite signs and the determinant is strictly negative. At a node the two levels are \(\pm\mu\). Filling the actual negative band consequently gives one particle in each helicity sector. The term \(2\bar b\) in the occupied energy cancels between opposite momenta.

## Relative shifts lower the ground energy

Take \(N_A=N_B=1\) and first set both shifts equal. At arbitrary subcritical relative shift the exact energy change per signed momentum after symmetric summation is
\[
 2F(p)-F(p+d_b)-F(p-d_b),\qquad F(z)=\sqrt{m^2+z^2}.
\]
This is strictly negative whenever \(d_b\ne0\) because \(F''(z)=m^2/F(z)^3>0\). A finite momentum set spanning all three directions thus makes the common-shift configuration a strict maximum along each nonzero relative-shift direction. A common shift remains invisible to the vacuum energy in this range.

The pair interpretation is direct. The relative current couples as \(d_b\tau_z\) in each helicity block. Its occupied-to-empty matrix element has magnitude \(m|d_b|/F(p)\), with gap \(2F(p)\). Both helicities together give the second-order change \(-m^2d_b^2/F(p)^3\). For \(E=\mathbf1\), \(d=k\) and a spatial momentum cutoff \(\Lambda\), the energy-density term is
\[
 -\frac{m^2|\beta_A-\beta_B|^2}{24\pi^2}
 \int_0^\Lambda\frac{k^4\,dk}{(k^2+m^2)^{3/2}}
 =-\frac{m^2\Lambda^2|\beta_A-\beta_B|^2}{48\pi^2}
   +O\!\left(m^4|\beta_A-\beta_B|^2\log(\Lambda/m)\right).
\]
The cutoff dependence affects the magnitude. The sign already holds for a single pair of momentum modes. If the two shifts are external multipliers their response measures a relative current. If they are proposed slow coordinates with a positive kinetic energy, this matter sector alone destabilizes their alignment. A shift-dependent link energy or a momentum constraint would change that problem.

## A relative lapse can leave the vacuum unchanged

Clocking a shared interaction joining two frames requires a prescription when the lapses differ. The symmetric affine assignment \(\mu=m\bar N\) amounts to allocating half the local interaction energy to each clock. At \(d_b=0\), the fermion block is \(\bar N(\eta p\tau_z+m\tau_x)\) plus the scalar \(\bar b+\eta\Delta Np\). Its occupied projector is independent of \(\Delta N\). The scalar vacua are also unchanged, and their energy exactly cancels the occupied energy at any positive pair of lapses. Nevertheless, the excitation dispersions contain \(\eta\Delta N p\); in the continuum their two high-momentum speeds are \(N_A\) and \(N_B\) in the calibrated spatial frame.

A different local prescription, \(\mu=m\sqrt{N_A N_B}\), yields a positive energy difference for unequal lapses. At fixed \(\bar N\), the exact difference from the equal-lapse value is
\[
 \frac{2m^2(\Delta N)^2}{\bar N\sqrt{p^2+m^2}
              +\sqrt{\bar N^2p^2+m^2 N_A N_B}} .
\]
Both prescriptions agree on the original equal-lapse Hamiltonian. Only the geometric-mean prescription supplies this restoring term. Both have the same adverse response to a relative shift at equal lapse. Volume-density clock factors independent of shifts preserve the shift calculation. More general couplings between the frames, and gravitational constraints imposed on the relative current, are outside its hypotheses.

The verifier diagonalizes all four fermionic bands at every momentum on a periodic \(5^3\) nearest-neighbor lattice with a nondiagonal spatial frame and nonzero common shift. It compares the complete filled projectors and checks the relative-current matrix prediction by independent finite-source ground energies. [Direct temporal-frame test](scripts/tensor_chiral_lapse_shift.py)
