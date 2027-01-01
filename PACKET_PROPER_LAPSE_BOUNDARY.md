# Proper time and the small-volume boundary in the Lorentz packet

The homogeneous Lorentz ports have a signed classical kinetic reading at every fixed nondegenerate smooth coframe in the ordered mesh limit. At fixed quantum of action there is an additional question about its domain. Removing a volume factor from the clock creates a finite endpoint in the kinetic coordinate. The original packet also has an explicit family of exact ground readings that become insensitive to lapse near this endpoint.

## Fixed-quantum homogeneous constraint

Use volume $v>0$, $\tau=\log(v/v_{\rm ref})$, and the invariant shape variable in $SL(3,\mathbb R)/SO(3)$. Set $v_{\rm ref}=1$ in formulas. For $A=q^{1/2}\pi q^{1/2}=P+p_\tau I/2$, $\operatorname{tr}P=0$, the microscopic smooth signed boost readout in the positive-shear orientation is $-vH_{\rm port}=2\operatorname{tr}(P^2)-3p_\tau^2/4$. The separately constructed two-clock comparison with a centered shape mark and two volume marks quantizes this normalization as
\[
 C=H_{\rm shape}+c\partial_\tau^2,\qquad
 H_{\rm shape}=-2\hbar^2\Delta_{SL(3)/SO(3)},\qquad c=3\hbar^2/4 .
\]
That comparison uses a prescribed relative sign and mark rates. The volume and shape measures here are $d\tau\,d\mu$. The following statement is conditional on this quantization or one with the same separated high-shape-energy symbol. [Clock calibration from the physical ports](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#which-microscopic-comparison-gives-one-light-cone) · [Five-replica ordering and densitized constraint](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#11-squaring-the-normal-constraint-in-the-five-replica-gram-model)

In a shape spectral fiber $H_{\rm shape}=E>0$, $C_E$ is essentially self-adjoint on $C_c^\infty(\mathbb R_\tau)$. Its distributional zero equation has the two independent frequencies $\pm\sqrt{E/c}$ in log volume. Now use a proper-lapse sandwich
\[
 H_{\kappa,E}=e^{-\kappa\tau/2} C_E e^{-\kappa\tau/2}.
\]
Proper lapse has $\kappa=1$. More generally the classical lapse relative to proper time is $N=v^{1-\kappa}$. For $\kappa\ne0$ let $x=2e^{\kappa\tau/2}/|\kappa|$ and $U\psi(x)=\sqrt{2/(|\kappa|x)}\,\psi(\tau(x))$. This is unitary onto $L^2((0,\infty),dx)$. Direct differentiation on the compactly supported core gives
\[
 U H_{\kappa,E} U^{-1}
     =c\left[\partial_x^2+\frac{1/4+\sigma^2}{x^2}\right],
 \qquad \sigma=\frac{2}{|\kappa|}\sqrt{\frac{E}{c}} .
\]
For $\kappa>0$, $x=0$ is the zero-volume end. For $\kappa<0$ it is infinite volume. The constant $1/4$ follows from the unitary density change.

Near $x=0$ both independent solutions $\sqrt{x}(x/x_0)^{\pm i\sigma}$ are square integrable. Infinity is limit-point. The minimal proper-lapse operator has deficiency indices $(1,1)$ on this fiber. Inserting these two asymptotics into the boundary Wronskian gives radial flux proportional to $\sigma(|A_+|^2-|A_-|^2)$. A self-adjoint domain fixes one relative phase $A_-=e^{i\theta}A_+$. A purely contracting or purely expanding log-volume branch does not give such a domain. Changing $x_0$ shifts the representation of $\theta$; the reflecting prescription has one independent scale modulo a discrete factor. Under the unitary dilation $u(x)\mapsto\rho^{1/2}u(\rho x)$ its phase changes by $-2\sigma\log\rho$. Only $\rho=e^{n\pi/\sigma}$ preserves a given domain in this fiber. These are properties of the supercritical attractive inverse-square operator after reversing the overall sign. [Dereziński and Richard, half-line domains and spectra](https://arxiv.org/abs/1604.03340)

The statement applies fiberwise if the domain preserves the measured homogeneous shape Casimir. A scalar $\hbar^2$ ordering shift replaces $E$ by $E+\mathrm{const.}$, leaving the obstruction for all sufficiently energetic shape fibers. In particular the five-replica offset $-3\hbar^2/8$ changes the threshold. The threshold fiber and nonpositive effective $E$ have different boundary behavior. No classification of a nonseparable boundary dynamics that exchanges shape with new degrees of freedom is assumed.

There is a spectral consequence. For $x_0=1$, $\sqrt{x}K_{i\sigma}(k x)$ is a decaying eigenfunction with **positive** proper-lapse eigenvalue $ck^2$. The two small-$x$ coefficients have ratio $\Gamma(i\sigma)(k/2)^{-2i\sigma}/\Gamma(-i\sigma)$. Imposing the phase fixes a geometric tower with neighboring eigenvalue ratio $e^{2\pi/\sigma}$. The scale is absent from the differential expression. The symmetric lapse rescaling has preserved the formal zero equation while changing the self-adjoint boundary problem.

## What the original spatial plaquette measures there

Take homogeneous physical rods $e_i=b\,\mathbf e_i$, proper volume $v=b^3$, and fixed trace-free canonical shape matrix $A=\operatorname{diag}(-K/2,K/2,0)$ with $K>0$. In the measured time-gauge Berry convention the three spatial boost components are $(K/b^2,-K/b^2,0)$ along their respective rod axes. Their signed smooth unit-lapse target is $-K^2/b^3$. With constant lapse and zero shift, the temporal side loops are identity for this diagonal configuration. Only the spatial $12$ commutator contributes to the exact lower-level sum. These are prescribed physical coframe and link labels.

Write $a$ for the mesh scale, $t=aK/(2b^2)$ and $g_1=\exp(t\sigma_1)$, $g_2=\exp(-t\sigma_2)$ for the spinor links. Put $g=g_1g_2g_1^{-1}g_2^{-1}$. The exact active Gaussian overlap $r$ satisfies
\[
 |r|\le \frac{16}{(2+\|g^{-1}\|_F^2)^2}.
\]
This follows from its precision determinant; all rod-dependent factors in its modulus are at most one. The bound is uniform in the chosen temporal lapse. In a unitarily rotated basis $g_1=\operatorname{diag}(e^t,e^{-t})$, $g_2=\cosh(t)I-\sinh(t)\sigma_1$. An off-diagonal element of $g$ then has magnitude $\cosh(t)\sinh(t)(e^{2t}-1)$. Since $\det g=1$, $\|g^{-1}\|_F=\|g\|_F$, giving $|r|=O(e^{-16t})$ as $t\to\infty$.

The signed lower level uses $\Delta=a^{-4}$, diagonal $d=a\,\operatorname{Im}(r-1)$ and squared off-diagonal amplitude $w=[-2\operatorname{Re}(r-1)-a^2|r-1|^2]/4$. Its integrated density for this one active plaquette is
\[
 E_a=\frac{d-2w/[\Delta-d+\sqrt{(\Delta-d)^2+4w}]}{a^3}.
\]
Thus as $b\to0$ at fixed $a$ it tends to $(\Delta-\sqrt{\Delta^2+2-a^2})/(2a^3)$ independently of lapse. Along $b=a^\eta$ with fixed $\eta>1/2$, the overlap bound beats every power of $a$, and $E_a=-a/2+O(a^3)$. The target proper-lapse density diverges on the same sequence. For $K=1$, $\eta=3/4$ and $a=1/256$, the exact microscopic density was $-0.0019531101$ while the proper-lapse expression gives $-262144$. Changing the lapse from $1$ to $1.4$ changed the measured lower level per volume by $-1.17\times10^{-56}$. The arbitrary-precision implementation is cross-checked against the original eight-real-coordinate packet at moderate boosts. [Native Gaussian levels, transform and boundary-spectrum checks](scripts/tensor_packet_proper_lapse_boundary.py)

This finite reading rules out uniform recovery of the proper-lapse generator across degenerating coframes at fixed canonical shear. At every fixed positive $b$ the usual small-link expansion remains available. The exact fast ground readings alone do not determine reflection, absorption or transmission for a wavefunction of the *slow* volume.

## A moving cutoff does not by itself select a domain

The small-link estimate first loses control at $aK/b^2$ of order one, or $x=2\sqrt v$ of order $(aK)^{3/4}$. To test what can follow from such a scale alone, impose a Dirichlet wall at $x_{\min}$. At zero proper-lapse energy its reflection multiplier in the fixed reference basis is exactly $-(x_{\min}/x_0)^{2i\sigma}$. This wall is a comparator; it was not obtained by evolving the packet. If $x_{\min}$ is proportional to $a^{3/4}$, dyadic mesh refinement gives a fixed phase step depending on $\sigma$. For a state with uniform spectral probability on $1\le\sigma\le3$ the absolute adjacent overlap is $|\sin(2s)/(2s)|=0.82932155$ where $s=-3\log 2/4$. Its reflected states cannot be norm-Cauchy. For an absolutely continuous incoming band the reflection operators converge weakly to zero as $x_{\min}\to0$ by oscillation, while preserving each norm. A physical boundary dynamics might select an extension, or a different relation between the two branches. That relation would require a microscopic calculation beyond a minimum volume or an energy saturation curve.
