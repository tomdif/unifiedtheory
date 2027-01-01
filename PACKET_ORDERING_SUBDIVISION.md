# Does a spatial clock fix the homogeneous ordering offset?

The weak-lapse cofactor and spectral-flag quantizations have the same homogeneous quadratic principal symbol and yield different additive constants in its densitized realization. Write $d$ for that dimensionless constant, taking the reported values $9/4$ and $-1$. A constant in the densitized clock becomes an inverse-volume multiplication in the proper-lapse clock. Its transformation law is sensitive to what counts as one microscopic cell. The first three comparisons use one action quantum $\hbar$ per independent canonical cell, the same symmetric sandwich for conversion to proper lapse, and additive physical cell volumes. The separate **direct proper-rod** implementation of the cofactor clock subtracts $21\hbar^2/(16v)$ relative to that sandwich and hence has effective $d=15/16$ in this comparison. The last section tests the actual determinant measured from Gaussian rods and also distinguishes an additive volume from the determinant of the pooled rods. [Cofactor port calculation](scripts/tensor_packet_quantum_boost_loop.py) · [Flag port calculation](scripts/tensor_packet_flag_kinetic.py)

## Spatial diffeomorphisms detect the regulator

If a cell has physical volume $V_C=\int_C v\,d^3x$, then an offset contributes $d\hbar^2 N_C/V_C$ to its integrated proper-lapse generator. The canonical cell momentum is integrated over the cell as well; this is why the factor is the inverse **cell volume**. On a fine mesh of coordinate counting density $\rho(x)$ the leading sum is
\[
 U[N]=d\hbar^2\sum_C N_C/V_C
 \ \sim\ d\hbar^2\int N(x)\frac{\rho(x)^2}{v(x)}\,d^3x .
\]
For cubes of coordinate side $a$, $\rho=a^{-3}$. This offset differs from an extensive constant even on a uniform geometry: $n$ equal cells covering volume $V$ give $n^2d\hbar^2/V$.

For an active spatial displacement $\xi$, $\delta v=\partial_i(v\xi^i)$. If the count density is held fixed, integration by parts on the torus gives the exact continuum Ward residual
\[
 \delta_\xi U[N]+U[\xi\cdot\nabla N]
    =-2d\hbar^2\int N(\rho/v)\,\partial_i(\rho\xi^i)\,d^3x .
\]
If $\rho$ is transported as a density, its variation cancels this term. The original two-normal-constraint commutator hides the offset because its local terms are proportional to $NM-MN$. The spatial–normal comparison therefore probes independent information. In an explicit smooth torus example the residual divided by $d\hbar^2$ was $-0.1809830$ for a fixed count and $-5.2\times10^{-12}$ for a transported count.

In a partition of prescribed proper volume $V_*$ per cell, $\rho=v/V_*$. The term becomes $(d\hbar^2/V_*^2)\int Nv\,d^3x$, a cosmological potential. Implementing this regulator dynamically would require a rule for how the degrees of freedom change when the rods change. More generally, with only a positive metric and no derivatives or auxiliary density, a scalar density of weight one is a constant times $v$: divide by $v$ and use transitivity of frame changes on positive matrices. Spatial covariance fixes this form and leaves its finite coefficient free. The vanishing of fast pin energies at identity holonomy with externally specified flat rods measures their static level. It does not evaluate the proper-lapse energy of a normalizable slow geometry wavefunction at fixed $\hbar$.

## Exact two-cell comparison at fixed quantum of action

To test the relative state explicitly, first keep only the log-volume clock, or restrict to a shape sector for which the additional shape contribution has been specified. For child $i$ use
\[
 H_i=\hbar^2 V_i^{-1/2}[\gamma\partial_{\log V_i}^2+d]V_i^{-1/2},
 \qquad \gamma=3/4 .
\]
Let $V=V_1+V_2$, $\tau=\log V$, $u=\log(V_1/V_2)$, and $x=V_1/V$. Exactly $d\log V_1\,d\log V_2=d\tau\,du$. Embed by $\psi(\tau)\mapsto\psi(\tau)\chi(u)$ with $\|\chi\|_2=1$ and even $\chi$. This definition preserves the physical **sum** of volumes, including for finite relative fluctuations.

Compressing $H_1+H_2$ in quadratic forms gives the original coefficient $\gamma$ and a new constant
\[
 d_{\rm eff}=(d+\gamma/4)\langle W\rangle
       -\gamma\int W|\chi'|^2du-\gamma/4,\qquad
 W=\frac{1}{x(1-x)}=2+2\cosh u .
\]
Indeed $\partial_{\log V_1}=x\partial_\tau+\partial_u$ and $\partial_{\log V_2}=(1-x)\partial_\tau-\partial_u$. Sandwich the sum with $V^{1/2}$ and integrate by parts. The $\partial_\tau^2$ coefficients sum to $x+(1-x)=1$, the cross term is a total $\tau$ derivative, and the relative form is $\sum_{w=x,1-x}\int|\partial_u(\chi/\sqrt{w})|^2=\int W|\chi'|^2+(1-W)|\chi|^2/4$. These statements require the indicated weighted integrals finite. The fixed-point condition $d_{\rm eff}=d$ reads
\[
 (d+\gamma/4)(\langle W\rangle-1)=\gamma\int W|\chi'|^2du .
\]
In this scalar channel $d=-1$ fails for every such normalized relative state. A Gaussian $\chi$ can preserve $d=9/4$ in compression at one split, with probability standard deviation $0.32749556$ in $u$. Relative shape kinetic energy has the opposite sign and can change these conclusions in the full gravitational sector.

There is a calibration available from the existing centered three-component volume mark. Its one-mark amplitude at log-volume separation $u$ is $\operatorname{sech}^{3/2}(u/3)$. **If the coherent overlap of two such marks prepares the relative state**, then $\chi\propto\operatorname{sech}^3(u/3)$. Direct integration gives $\langle W\rangle=7.15417545$ and $\int W|\chi'|^2=2.12649123$. The one-split fixed offset would be $0.07165225$. For daughter offset $9/4$ the measured compression formula gives $15.65593423$; for $-1$ it gives $-7.59513597$. The overlap is an existing microscopic measurement. Identifying it with the daughter preparation is an additional hypothesis. [Volume mark and its return](scripts/tensor_packet_shape_speeds.py)

For two distinct child lapses, exchange symmetry makes the compression proportional to $(N_1+N_2)/2$. The uncompressed principal action has a component proportional to $(N_1-N_2)(x-1/2)\chi\,\partial_\tau^2\psi$, odd in $u$. Its norm is nonzero for every ordinary even finite-width $\chi$. No adjustment of the scalar offset can cancel a highest-derivative leakage for all $\psi$. For example for symmetric beta fractions with parameters $(2,2)$, the rms coefficient per unit lapse difference is $1/\sqrt{20}$. On a refining smooth lapse the actual difference is small; summability over many spatial cells and their states is a further question.

## A positive microscopic model that intertwines common-lapse refinements

There is an exact solution of the refinement problem for a different microscopic volume measurement. Give daughter $i$ a register of $D_i=2\alpha_i$ independent real Gaussian coordinates $Y_i$ and read $V_i=|Y_i|^2/4$. Conditional on total volume the fractions $x_i=V_i/V$ have the Dirichlet density with parameters $\alpha_i$. In joint log-volume measure $d\tau\,dx_1\cdots dx_{n-1}/\prod_i x_i$ the normalized relative wave amplitude is
\[
 \chi_\alpha(x)=
 \left[\Gamma(\alpha_0)/\prod_i\Gamma(\alpha_i)\right]^{1/2}
        \prod_i x_i^{\alpha_i/2},\qquad \alpha_0=\sum_i\alpha_i .
\]
This follows either from the independent radial Gaussian densities or from the simplex beta integral. Grouping the registers and then splitting them again gives exactly the same normalized amplitude as the direct split, since both the powers and gamma normalizations telescope. [Simplex integrals](https://dlmf.nist.gov/5.14)

There is an operator identity before taking an expectation. Using $\partial_{\log V_i}\log\chi=(\alpha_i-\alpha_0 x_i)/2$ gives
\[
 \frac{V^{1/2}\sum_i H_i V^{1/2}[\psi(\tau)\chi_\alpha]}{\hbar^2\chi_\alpha}
 =\gamma\psi''+
 \left(\sum_i\frac{d_i+\gamma(\alpha_i-1)^2/4}{x_i}
              -\gamma(\alpha_0-1)^2/4\right)\psi .
\]
Thus $d(\alpha)=-\gamma(\alpha-1)^2/4$ intertwines the entire common-proper-lapse expression through this isometry at every finite subdivision. For integer $D_i$ it follows independently by reducing $\gamma\hbar^2\sum_i\Delta_{Y_i}$ to joint radial functions. Each register's regular Euclidean radial realization specifies the domain, including the origin, and the total radial sector is invariant under the joint free evolution. In the verification, dimensions $(3,4,5)$ gave offsets $(-0.046875,-0.1875,-0.421875)$ and coarse offset $-4.6875$. Differentiating the proper-lapse sandwiches directly on a complex wavefunction gave the same pointwise action as the coarse radial operator. [Ward, Gaussian mark, subdivision and odd-lapse checks](scripts/tensor_packet_volume_subdivision.py)

The general Dirichlet algebra is valid for positive real $\alpha_i$ with an appropriate endpoint domain. A family with concentration proportional to coordinate cell size can continue to smaller cells, but its equal-daughter fraction variance $1/[4(2\alpha+1)]$ approaches $1/4$ as $\alpha\to0$. It does not approximate two equal smooth volumes in that limit. Physical Lorentz rods measure $\det e$ rather than a squared Euclidean radius. This example establishes how microscopic degrees of freedom can select a running offset and a compatible coarse embedding. It does not select either absolute gravitational coefficient. That would require the conditional *joint shape and volume state* of the daughter cells, their clock normalization and a measurement of a proper-lapse response in that state.

## Native conditional daughter rods and the proper-lapse domain

Condition on the same positive number $m$ of independent active side tags for each of three rods in each of two daughters viewing the same coframe. The three Cartesian coordinates of a single observed rod, after the repository's $\sqrt2$ calibration, have independent variance $1/4$. Let $A_L,A_R$ be the daughter matrices of sample means and $C=(A_L+A_R)/2$ the physical pooled estimator. Under the bare measurement the parent and difference are independent. Given $C$,
\[
 A_L=C+X,\qquad A_R=C-X,\qquad X_{ij}\ \text{independent }{\cal N}(0,\sigma^2),
 \qquad \sigma^2=1/(8m).
\]
The relative wavefunction in these measured Cartesian coordinates is proportional to $\exp(-\|X\|_F^2/(4\sigma^2))$. A change of parent wavefunction in the pooled coordinate leaves that relative factor in this specified preparation. If the physical rods have a nonzero smooth gradient between the two blocks there is a mean difference; the exact centered moment formulas here use equal true rods. Work at $\det C>0$. Constants for daughter coordinate volumes cancel in all integrability thresholds. [Original rod means and tag variances](PACKET_RELATIONAL_FRAME.md#local-frame-estimate-in-the-original-tagged-vacuum)

Write $D_L=\det A_L$ and $D_R=\det A_R$. Multilinearity in the columns gives the identities
\[
 \frac{D_L+D_R}{2}=\det C+C:\operatorname{cof}X,\qquad
 {\mathbb E}[(D_L+D_R)/2\mid C]=\det C,\qquad
 \operatorname{Var}[(D_L+D_R)/2\mid C]=2\sigma^4\|C\|_F^2 .
\]
Indeed the cofactors of $X$ have zero means, variances $2\sigma^4$ and distinct cofactors have zero covariance by independence. Thus additive *signed* volume is unbiased relative to the pooled measurement; equality fails in individual outcomes. Cutting to the two-positive branch changes these signed moments.

**Sharp thresholds.** Conditional on $D_L,D_R>0$, an individual daughter has finite negative moment $\mathbb E[D_L^{-s}]$ exactly for $0\le s<1$. The aggregate has finite $\mathbb E[(D_L+D_R)^{-s}]$ exactly for $0\le s<2$. Here are two proofs of the different boundaries.

* Near $A_L=C(I-ww^T)$ for any unit $w$, $A_L$ has rank two while $A_R=C(I+ww^T)$ has determinant $2\det C>0$. The Gaussian density is strictly positive. Using $\det A_L$ as a smooth transverse coordinate gives divergence for $s\ge1$. Conversely, condition on its first two columns $\ell_1,\ell_2$, and set $h=\ell_1\times\ell_2$. Then $D_L=h\cdot\ell_3$ has a Gaussian density bounded by $1/(\sqrt{2\pi}\sigma |h|)$. The mean of $|h|^{-1}=|\ell_1|^{-1}|P_{\ell_1^\perp}\ell_2|^{-1}$ is at most $\sigma^{-2}$: the inverse radial moments for centered Gaussian dimensions three and two are $\sqrt{2/\pi}/\sigma$ and $\sqrt{\pi/2}/\sigma$, and translating either mean can only lower its inverse radial moment. This gives a bounded determinant density, also when multiplied by $\mathbf1_{D_R>0}$ before taking its marginal.
* For the aggregate use $Y=C^{-1}X$. Its Gaussian density is dominated by a finite multiple of that of a scaled real matrix with independent centered Gaussian entries. Then $|D_LD_R|$ is $(\det C)^2\prod_{\lambda\in\operatorname{spec}Y}|1-\lambda^2|$. In the real Gaussian Schur eigenvalue formula the Vandermonde factor has zeros at coincidences, and the remaining factors are smooth and bounded locally with Gaussian tails times polynomial bounds. For each real eigenvalue the singularity $|1-\lambda^2|^{-s/2}$ is integrable for $s<2$. A complex conjugate pair contributes $|1-z^2|^{-s}$ in two real dimensions, also integrable for $s<2$. Hence $\mathbb E|D_L D_R|^{-s/2}<\infty$, bounding the inverse sum by AM–GM on the positive branch. At $Y=\operatorname{diag}(1,-1,0)$ both determinant zeros are regular with independent gradients. In a neighborhood their values give two transverse coordinates, with positive Gaussian weight. Integrating $(D_L+D_R)^{-s}$ in their positive quadrant diverges for $s\ge2$. [Edelman's joint real-Gaussian eigenvalue density](https://math.mit.edu/~edelman/publications/probability_random.pdf)

This is a domain test at fixed positive $\hbar$ and any finite tag count. Multiplication by $(D_L+D_R)^{-1/2}$ is defined on the conditional positive-branch state. Multiplication by $D_L^{-1/2}$ is not. The inner operation in a daughter proper-lapse sandwich thus already lacks a vector on this state, regardless of its reported ordering constant. Integrating over any nonzero parent probability supported on positive nonsingular $C$ preserves the obstruction. A unitary change from Cartesian coordinates to shape and volume has no effect on this norm test. The result concerns the specified product of operators; an extension obtained from a different differential expression or regulated form would require its own domain and convergence argument.

**Coefficient and order of limits.** Define the unnormalized right-positive marginal $p_C^+(t)\,dt=\Pr(D_L\in dt,D_R>0\mid C)$. It is continuous with $p_C^+(0)>0$. To see continuity, condition on the first two columns of both frames. With $g=r_1\times r_2$ for the right columns, $(D_L,D_R)$ has conditional means $(h\cdot c_3,g\cdot c_3)$ and covariance entries $\sigma^2(|h|^2,-h\cdot g,|g|^2)$. The two normals are nonparallel almost surely for invertible $C$. Multiply the conditional $D_L$ density by $\Pr(D_R>0\mid D_L=t,h,g,\ell_1,\ell_2)$, a continuous Gaussian tail. The preceding integrable bound permits passage to the limit. The regular rank-two patch supplies strict positivity. It follows that
\[
 \mathbb E[\mathbf1_{D_R>0,\ \delta<D_L<t_0}/D_L\mid C]
     \sim p_C^+(0)\log(t_0/\delta)\qquad(\delta\downarrow0,\ t_0>0).
\]
For probabilities normalized on the two-positive branch the coefficient is divided by its probability.

Writing $s_*=\sigma_{\min}(C)>0$, the coefficient has the exact small-noise rate
\[
 \lim_{\sigma\downarrow0}-2\sigma^2\log p_C^+(0)=s_*^2 .
\]
In the coarea formula, the closest singular matrix to $C$ is obtained by removing a least singular direction. Its complementary right frame has positive determinant. A small regular surface patch around this minimizer gives the lower bound on the density at its exponential scale. For the upper bound split the Gaussian exponential into powers $1-\epsilon$ and $\epsilon$, $0<\epsilon<1$. The first supplies $\exp[-(1-\epsilon)s_*^2/(2\sigma^2)]$ on the singular surface; the second is bounded after integration by the polynomial density estimate above at width $\sigma/\sqrt\epsilon$. Let $\epsilon\downarrow0$. The same argument on $0<t<t_0<s_*^3$ uses distance at least $s_*-t_0^{1/3}$, since a determinant-$t$ matrix has least singular value at most $t^{1/3}$.

In particular, when $\log(t_0/\delta)$ grows subexponentially in $m$, the rare-event contribution in that interval goes to zero as $m\to\infty$. On $D_L\ge t_0$ bounded convergence in probability gives the limiting reciprocal $1/\det C$. Thus one specified joint count–cutoff limit recovers a useful local inverse reading around a nondegenerate coframe. Removing the cutoff first diverges at every finite count. Extension to many cells would require a uniform lower margin on the true singular values and control of the cell count as well. No cutoff removal here defines an unregulated daughter sandwich on the original finite-count state.

For $C=\operatorname{diag}(.9,.66,.32)$ and $m=1$, the measured signed variance was $0.0420562$ against $0.0421250$. Integration over the third column gives $p_C^+(0)\simeq1.64905$; the reciprocal integral over $[10^{-7},10^{-6}]$ divided by $\log 10$ was $1.6490472$. At $m=64,128$ the logarithmic density slope gave $0.10105$ against the limiting $0.1024$. These checks use the actual count-conditioned Gaussian rod measurements. They determine a conditional preparation and its domain, not a unique gravitational refinement or choice of signed extension. [Conditional covariance and inverse-moment tests](scripts/tensor_packet_volume_subdivision.py)

## Can a finite native apparatus select a positive, evolution-invariant domain?

**A bound for any positive volume meter.** For a parameter-independent positive quantum measurement with outcome $V\ge0$ and any two pure input states,
\[
       \mathbb E_{\Omega_F}[V]\,\mathbb E_{\Omega_E}[V^{-1}]
          \ \ge\ |\langle\Omega_F,\Omega_E\rangle|^2 .
\]
Take a measurement isometry and apply Cauchy–Schwarz to the images with factors $(V+\delta)^{1/2}$ and $(V+\delta)^{-1/2}$, then send $\delta\downarrow0$. This argument includes arbitrary fixed ancillas and deterministic dynamics before the readout. At fixed finite rod counts the Gaussian pin of a nonsingular $E$ has nonzero overlap even with a rank-two frame at identity links. For a single complete frame with $m$ observations per rod the squared overlap of the calibrated mean-coordinate states equals $\exp(-m\|E-F\|_F^2)$. The unconditioned tagged products also have strictly positive overlap. Consequently no such finite apparatus can both calibrate its mean to tend to zero along positive frames approaching degeneracy and give a finite inverse expectation on an overlapping pin. The bound only uses the mean near that boundary. A device supplied with the true external coframe as a control does not perform this experiment.

**Actual time evolution strengthens the domain test.** At identity links each of $M$ identical finite-spacing pins is $\Delta(I-P)$, with $P$ its rank-one vacuum projection, and independent pins commute. The total fast spectrum is $0,\Delta,\ldots,M\Delta$, with simple ground $\Omega$. Its unitary $U(t)$ gives exactly
\[
  P_\Omega=\frac1{M+1}\sum_{j=0}^{M}
      U\!\left(\frac{2\pi\hbar j}{(M+1)\Delta}\right).
\]
If $\Omega$ lies outside the linear inverse-volume domain $\mathcal D$, then $U(t)\psi\in\mathcal D$ for all $t$ forces $\psi\perp\Omega$. Indeed the displayed projection would otherwise put a nonzero multiple of $\Omega$ in $\mathcal D$. Even a nonempty open interval of tested times suffices, by inverting a finite Vandermonde system. Hence a dense native-evolution-invariant core contained in this inverse domain cannot exist. Any invariant subspace inside it is at least the fast gap above the unique bare vacuum. This applies if the physical meter assigns zero to incomplete readings, and also when its continuous, positive, complete-outcome inverse has the divergence established above. It is not a statement that the individual operators have no dense domains or that other Hamiltonians have this finite spectrum.

Postselection of active tags is not invariant. Write a local pin ground as $\Omega=\sqrt{1-w}|0\rangle+\sqrt w\,|1,f\rangle$. From the active state $|1,f\rangle$ the exact probability of an inactive outcome at time $t$ is $4w(1-w)\sin^2(\Delta t/(2\hbar))$. Finitely many independently prepared active pins thus have positive probability of becoming entirely inactive at generic times. There are also strictly protected active states: use a first Hermite excitation in an unused Gaussian coordinate orthogonal to $f$, and keep the measured rod wavefunction in its other coordinates. At zero link the pin acts as $\Delta I$ on that orthogonal sector. It can preserve prepared rod data at the expense of a fast excitation and supplies no proper-lapse evolution there.

## Redundant rods give a finite inverse on complete outcomes

Within each physical block divide the observations of each of the three rods into $r$ disjoint groups with equal positive count. Assemble their independent calibrated means $A_1,\ldots,A_r$ into the $3\times n$ real matrix $Y=[A_1\cdots A_r]$, $n=3r$. A volume and spatial metric readable from these same observations are
\[
       G=YY^T/r,\qquad V_{\rm gram}=\sqrt{\det G}.
\]
These use no external coframe. For full-support Gaussian rod noise of per-entry variance $\sigma^2$ within each subframe, $G>0$ almost surely. Gram–Schmidt on the three rows gives $V_{\rm gram}=r^{-3/2}R_1R_2R_3$. Conditional on the preceding rows, the length $R_i$ is that of a possibly shifted isotropic Gaussian in dimension $n-i+1$. The centered inverse radial moment in dimension $d$ is $\sigma^{-s}2^{-s/2}\Gamma((d-s)/2)/\Gamma(d/2)$ for $s<d$, and shifting the mean can only decrease it. The last residual has positive conditional density at its origin. Therefore
\[
    \mathbb E[V_{\rm gram}^{-s}]<\infty\quad\Longleftrightarrow\quad s<n-2
         \quad(s\ge0).
\]
With $r=2$ this includes $s=2$, so the complete-outcome Gaussian is in the operator domain of $V_{\rm gram}^{-1}$. Spatial inverse metric readouts require one further subframe. The Schur complement gives $(G^{-1})_{33}=r/R_3^2$ exactly, and the same holds after permuting rows. Hence the inverse metric is defined as an operator on the Gaussian precisely when $n-2>4$, i.e. $r\ge3$. For three centered subframes at $\sigma=1$, the tests gave $\mathbb E[V_{\rm gram}^{-2}]=0.12897$ against the exact $27/210$, and $\mathbb E[((G^{-1})_{33})^2]=0.60655$ against $9/15$. The local integrability statements also apply to Schwartz wavefunctions with rapid decay: on bounded regions their densities are bounded by a Gaussian multiple, and homogeneity controls large shells. Conditioning on the total pooled parent estimate alone leaves a nonsingular, uniformly comparable column covariance on either daughter. The same thresholds hold there.

The finite-sample bias is measurable. At a true rank-two frame with singular values $s_1,s_2,0$, rotational invariance lets the first two residual lengths tend to $\sqrt r\,s_1,\sqrt r\,s_2$ as $\sigma\to0$. The independent final residual has exactly the central law $\sigma\chi_{n-2}$. Thus
\[
  \mathbb E[V_{\rm gram}]/\sigma
       \longrightarrow s_1s_2\,\mathbb E[\chi_{n-2}]/\sqrt r .
\]
At true singular values $.9,.66,0$ the measured ratio at $\sigma=.015$ was $0.87663$, against $0.87562$ in the limit. At fixed positive true $E$, $\mathbb E G=EE^T+3\sigma^2I$. Increasing only the number of subframes while keeping the count per estimate fixed retains this metric bias. Growing the count per subframe removes it on a nondegenerate coframe. A positive fallback on incomplete tag patterns can extend this meter to the full finite Hilbert space. Its value is a calibration choice. For fixed labels the finite Gaussian pin evolutions preserve Schwartz regularity of the components on good patterns, and the positive fallback handles the other finite patterns. The resulting measurement still does not generate a proper-time Hamiltonian.

The redundancy changes a physical readout. If the measured subframes are used as input rods for the native cofactor phase, preserving their mean phase for every applied boost in a common internal frame fixes the cofactor of an effective frame to $B=r^{-1}\sum_j\operatorname{cof} A_j$. Where $\det B>0$ its effective proper volume must then be $\sqrt{\det B}$. For $r=2$ take $A_1=I$, $A_2=\operatorname{diag}(-1,-2,1/2)$, both of determinant one. Their $B=\operatorname{diag}(0,1/4,3/2)$ has rank two. More generally use $r-1$ copies of $I$ and a last cofactor with diagonal $(-(r-1),-1/2,2)$. It has positive determinant and thus comes from an invertible positive-orientation frame. The cofactor map on $GL^+(3)$ is a diffeomorphism, so an open Gaussian neighborhood gives strictly positive density transversely to this zero of $\det B$. Even conditioning on positive constituent orientations and $\det B>0$, the inverse-square volume expectation of this **flux-preserving** pooling diverges for each finite $r\ge2$. The Gram pool loses relative internal orientations. Rotating one subframe independently leaves $G$ unchanged while changing the mean cofactor, including its rotation-invariant norm. Thus full boost matching cannot simply be appended to the positive Gram meter. [Finite pin evolution, exact moments and cofactor crossing checks](scripts/tensor_packet_volume_subdivision.py)

Finally consider the earlier supercritical proper-lapse extension test. On the rectangular chart use $\tau=\log V_{\rm gram}$ and unimodular shape $S=G/V_{\rm gram}^{2/3}$. Under $Y\mapsto e^{t/3}Y$ the Lebesgue density multiplies by $e^{nt}$, so its radial factor is $V_{\rm gram}^n\,d\tau$ times a shape and angular measure. A smooth bounded Gaussian preparation observed through a compact shape window has normalized log-volume amplitude $O(V_{\rm gram}^{n/2})$ at zero volume. Its log derivatives obey the same bound. After fixed shape spectral testing, both boundary coefficients of the supercritical proper-lapse modes $V^{1/2}\exp(\pm i\sqrt{E/c}\log V)$ vanish on these tests. Such regular preparations are compatible with every reflection phase; their endpoint behavior does not choose the self-adjoint proper-lapse dynamics. [Proper-lapse domain and boundary phases](PACKET_PROPER_LAPSE_BOUNDARY.md)
