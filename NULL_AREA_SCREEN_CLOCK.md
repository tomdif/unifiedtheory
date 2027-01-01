# An area clock coupled to a propagating Gaussian screen

The area of a positive Gaussian screen is the squared norm of its displacement. Its two measured shear polarizations have the correct area-dependent stiffness. In the uncoupled model, two colliding radial waves propagate the square root of the area as a free field. Coupling the screen to two signed collective spin coordinates changes which variable propagates. This gives the twist-free two-Killing vacuum Einstein system on a constrained classical branch, an exact finite-stiffness wave family, and a controlled finite-stiffness approximation to a curved Kasner metric. [Positive screen model](AREA_WEIGHTED_SHEAR_WAVE.md) · [Two independent flat-chart calibrations](EXCHANGE_CLOCK_SPATIAL_SHIFT.md)

## The measured spin pair and its local coupling

Use the canonical axial limit of the five-bond four-spin clock. Its coordinate-gradient matrix is \(K^{-1}=I-|I\rangle\langle I|\) on symmetric spatial tensors in the Frobenius metric. On the two coordinates \(q_{xx}=q_{yy}=w, q_{zz}=b\), the line element is \(-2dw^2-4dw\,db\). With the calibrated gain \(g\) define
\[
 u=-2w/g,\qquad V=-gb+g^2u/4.
\]
The native metric is exactly \(-2du\,dV\) and its linear curvature row is \(u''\), with prime the spatial derivative. The signed inertia here uses the excited coherent reference of the exchange and the matched longitudinal spring. The passive ground of a single cell has a different inertia. [Spin and spring calibration](EXCHANGE_CLOCK_SPATIAL_SHIFT.md)

Take the real screen displacement \(f(y)\) with two internal labels and the positive potential \(W(f)\) of the Gaussian screen. The combined constant field-space metric is \(G_0=-2du\,dV+2\|df\|^2\). Use the local penalty
\[
 U=\tfrac12 m^2(u-\|f\|^2)^2+\tfrac12\Delta^2 W(f).
\]
In conformal time the Lagrangian is one half the difference of temporal and spatial norms for \(G_0\), minus \(e^{2V}U\). The local clock densities before conversion to proper lapse are
\[
 h=u''+\tfrac12(p^tG_0^{-1}p+y'^tG_0y')+e^{2V}U,\qquad
 d=-p_V'+p_Iy'^I,qquad y=(u,V,f).
\]
The spatial shift sends \(V\) to \(vV'+v'\) and \(u,f\) to ordinary scalars. Thus the penalty has density weight two. The cross bracket of the potential with the momentum kinetic term has no differentiated lapse and cancels in the antisymmetrized normal bracket. On \(\|f\|>0\) the proper length readout is \(r_z=e^V/\|f\|\). It transforms as a one-dimensional length density. Dividing \(h\) by this rod gives the three classical deformation brackets with structure function \(1/r_z^2\) as in the axial calculation. The choices of the squared-difference coupling, relative stiffness, and readout of \(e^V\) as the geometric mean of the two side-face areas are inputs to this model.

## Nonlinear dynamics selected by the locking

On the regular positive branch of the zero set, \(u=A=\|f\|^2\), \(f=\sqrt A\,\psi_M\), \(\det M=1\). With \(\rho=\ln r_z\), the side-face readout gives \(V=\rho+\tfrac12\ln A\). For a normalized real Gaussian, \(\langle\psi_M,d\psi_M\rangle=0\) and \(\|d\psi_M\|^2=\mathrm{tr}[(M^{-1}dM)^2]/8\). Direct pullback gives
\[
 G_0\big|_{U=0}=-2dA\,d\rho-\frac{dA^2}{2A}
          +\frac{A}{4}\mathrm{tr}[(M^{-1}dM)^2].
\]
Along with the unchanged linear improvement \(A''\), this is the nonlinear vacuum Einstein target with two orthogonally transitive spacelike symmetries. Both shape responses came from the same screen. The overall common scale is arbitrary. Changing the displacement coefficient in \(G_0\) from two to another value changes the shape and radial responses; flat-coordinate calibration selects two in the displayed units. The area lock has spacelike normal of squared inverse-metric norm \(2A\), orthogonal to the screen normals. Its linear squared frequency is \(2m^2 A e^{2V}\). Constraint reduction here means holonomic reduction with the normal velocities removed. It does not by itself imply convergence of every finite-strength solution to that reduction.

An exact finite-strength propagation test is available. For a one-way profile of \(t-z\), set \(u=A\) and \(f=\sqrt A\,\psi_M\) pointwise. The ambient wave equations hold because the wave operator and both potential gradients vanish. The two constraint densities reduce to one optical equation. With measured longitudinal rod one, \(V=\ln\sqrt A\), it is
\[
  (\sqrt A)''=-\tfrac18 \operatorname{tr}[(M^{-1}M')^2]\sqrt A .
\]
These primes now denote derivatives along the wave. The direct metric curvature computed from \(ds^2=-dt^2+dz^2+A M_{ab}dx^a dx^b\) has \(R_{uu}=0\) for precisely this relation (here the subscript denotes the null direction). A finite pulse with noncommuting transverse shapes gave exit area 0.73835066 and area rate −0.48057151 from unit entrance area. The largest independently evaluated clock or curvature residual was \(6.3\times10^{-15}\). The finite strengths refer to the continuum coupled classical fields; the full strained Gaussian profile uses the internal oscillator limit.

## A curved homogeneous solution at finite locking strength

Keep a constant shape, set \(r=\|f\|\), and use spatially uniform data. Write \(F=u-r^2\). The exact homogeneous equations and constraint are
\[
 \ddot u=m^2 e^{2V}F^2,\quad \ddot V=m^2 e^{2V}F,\quad
 \ddot r=m^2 e^{2V} rF,\qquad
 -\dot u\dot V+\dot r^2+\tfrac12 m^2 e^{2V}F^2=0.
\]
For \(p>0\) start at \(r=1,\dot r=p/2, V=0,\dot u=p, F=-p^2/(4m^2)\), choosing \(\dot V\) from the exact constraint. On fixed time intervals with \(1+pt>0\), the limit is \(A=1+pt,\ V=\tfrac14\ln A,\ \rho=-\tfrac14\ln A\). In proper time the three lengths have the nonflat Kasner powers \((2/3,2/3,-1/3)\).

For control of the fast direction set \(c=e^{2V}(2r^2-F)\). Then \(\ddot F+m^2cF=-2\dot r^2\). On a compact neighborhood of the limit with bounded velocities and \(c>0\), use the energy \(E=\dot F^2/2+m^2c F^2/2+2\dot r^2F\). Its derivative is \(m^2\dot c F^2/2+4\dot r\ddot r F\), bounded by a constant times \(m^2 F^2\) since \(\ddot r=m^2e^{2V}rF\). Completing the square and integrating this inequality gives \(F=O(m^{-2}),\dot F=O(m^{-1})\) with the stated prepared data. Consequently \(u,\dot u\) approach the linear solution with error \(O(m^{-2})\), \(r,\dot r\) follow from \(r^2=u-F\), and the constraint controls \(\dot V\) with \(O(m^{-1})\) error. These estimates close the compact-neighborhood bootstrap on each fixed regular interval. They concern the metric and first derivatives. At \(p=0.8\) on \([0,2]\), the largest measured area or log-rod error decreased from 0.00247 at \(m=8\) to 0.00000812 at \(m=128\). [Native pair, null pulse and finite-strength integration](scripts/tensor_null_area_screen.py)

This clock combines new oscillator degrees of freedom with a signed spin generator and a prescribed squared-difference interaction. The validation concerns a classical sector. The coupled quantum ground, the removal of the stiff-mode zero-point forces, and a generally inhomogeneous finite-strength singular limit require additional dynamics or estimates.
