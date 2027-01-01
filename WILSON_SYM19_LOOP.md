# A Ward formula and a finite sym19 one-loop threshold test

25 December 2026 AST · Derivation for review · [Route B Wave 28](mass_gap_swarm_20261221/route_b_affinity/WAVE28_OMEGA1_KERNEL_OPT_AND_0600_POLCHINSKI_LSI.md) · [Gaussian certificate](WILSON_SYM19_ZONE.md) · [Abelian controls](WILSON_SYM19_ABELIAN.md) · [Program](scripts/wilson_sym19_loop.py)

## 1. Quantity evaluated

Use the $SU(2)$ Wilson bare action and polar block of the [Gaussian certificate](WILSON_SYM19_ZONE.md), with the same path weights and $\alpha=19$. Work on the periodic $(2N)^4\to N^4$ pair. Use Lie algebra coordinates in the imaginary quaternions. Our normalization is $[x,y]=2x\times y$. Use the first coarse direction for a homogeneous unit color twist and divide all squared speeds by $N^4$. We calculate the sum of two **formal finite-dimensional Gaussian contractions** in the convention of Route B Waves 26–28.

1. The flat part $c_{\rm f}$ is the coefficient of $-b^{-1}$ in the formal expansion of the conditional harmonic lift at flat coarse links. Take the stationary expansion at the trivial connection modulo the fine gauge transformations fixed to one at the coarse vertices.
2. The thermal part $d_{\rm t}$ is the expected quadratic coefficient of the classical squared speed on a transverse Gaussian coarse field. Remove the zero momentum of that Gaussian. Follow the constant color twist with the first-order horizontal correction at nonzero momenta as in the [Wave 27 code](mass_gap_swarm_20261221/route_b_affinity/verify_wave27.py). Include the change of squared input norm. We evaluate $c_{\rm p}=c_{\rm f}-d_{\rm t}$.

These definitions specify a projected contraction at one loop. They give no control of the remaining terms of a low-temperature expansion in volume, the distribution of the exact coarse zero modes or the optimal eigenfunction at nonzero background. In particular a growing box of thermalized $SU(2)$ connections cannot simply be replaced by a transverse Gaussian with its zero modes omitted. No claim here about the interacting lift makes that replacement.

## 2. Real-space data and symbols

Fix the fine spanning tree in each cell by connecting each nonzero binary corner to the one with its first set bit removed. The remaining 49 red links in each cell have logarithms $x_e$. Write $l\in\mathbb Z^4$ for the cell, $d_e$ for the offset of the cell at the head of red link $e$ relative to its tail cell. Put $c_e=(d_e)_1$ and $u_e=c_e/2$. We use coordinates with the first direction indexed by 1 in the text and 0 in the program. For the four coarse links write $P=\operatorname{diag}(1,0,0,0)$. For the red links put $D=\operatorname{diag}(u)$ and $C_0=\operatorname{diag}(c)$.

Let $C_u,C_v$ have one row per red edge and one column per tree edge. Fill each row with the incidence indicators of the routes from the corresponding anchor to the tail and the head respectively. Set
$$
 \begin{split}
      C(k)&=C_u-\operatorname{diag}(e^{ik\cdot d_e}) C_v,\\
      A(k)&=C_u+\operatorname{diag}(e^{ik\cdot d_e}) C_v,\qquad
      G(k)=I+C(k) C(k)^*,\\
      L(k)&=C(k) A(k)^*D-\operatorname{diag}(A(0)C(0)^*u),\qquad
      U(k)=C_0-L(k).
 \end{split}                                                       \tag{1}
$$
$G$ is the cometric of the reduced fine variables at zero. Our Fourier convention has a multiplier $e^{ik\cdot d}$ when evaluating a variable $d$ cells ahead.

Take the action divided by $b$. Let $J$ be its joint Hessian at the identity on the reduced fine and coarse log fields $(x,y)$, for one color. It is the sum of outer products of the oriented red face sums, plus 19 times those of the weighted red path sum minus its coarse link, with phases at the cells used in each sum. Write
$$
 J=\begin{pmatrix} H&-B\\-B^*&19I\end{pmatrix},
 \quad K=H^{-1},\quad R=K B,\quad H_c=19I-B^* R.
$$
Here $B$ is the block in the Hessian, unrelated to any bare coefficient. $H$ is positive at every momentum. A zero field has zero fine curl and zero blocked sums, hence is a gradient with constant anchor values, and vanishes in tree gauge. At zero momentum this argument includes periods, since a nonzero fine period would give a nonzero coarse period. At nonzero momentum a curl-free Bloch field is a gradient by the ordinary Fourier difference equations. The same argument gives $\ker H_c=\mathbb C d$, $d_i=1-e^{ik_i}$, for $k\ne0$. Put $W=H_c^+$ there. The uniform response at $k=0$ along the first direction is $c$, with $G(0)u=c$ and $u^t c=4$, by direct inspection of the tree. Thus for $\mathbf n$ a unit color vector
$$
                 f(x)=\sum_{l,e} u_e\,\mathbf n\cdot x_{le}
$$
is the leading harmonic potential.

We need one cubic vertex, without any quartic arrays. Put $z=K(0)u$ and let $V_3$ be the cubic part of the action divided by $b$. For two colors perpendicular to $\mathbf n$ choose an oriented frame $(\mathbf n,\mathbf e_1,\mathbf e_2)$. Define the skew symbol $M$ by the real bilinear expression
$$
 -\partial_{(z\mathbf n,0)}V_3(x,y)=
       \langle (x^1,y^1), M (x^2,y^2)\rangle .                       \tag{2}
$$
Here the derivative is uniform in the cells and superscripts denote color components. The brackets in real space sum over all cells. Write $M_0$ for its red-red block, $M_c=\binom{R}{I}^{\!*} M\binom{R}{I}$, using the vertical stack of $R,I$. In (2) the only cubics per plaquette or pin are
$$
       a\,b_1\cdot\sum_p w_p\sum_{i<j} l_{pi}\times l_{pj}.
$$
Here $l_{pi}$ are the signed red logs, $b_1=\sum_p w_p\sum_i l_{pi}$ less the coarse log for a pin, and $a$ is 1 on a face with one path and 19 on a pin. This follows from quaternion multiplication to order two in the imaginary part. Polar normalization changes no term of that order. In the relative log the cross product of the average linear term and the coarse log is perpendicular to $b_1$. This proves the cubic formula. For example $u$ paired with the quadratic term of the classical minimizer is exactly the skew form $M_c$, by differentiating the stationary equation.

## 3. The two cancellations

The following identities concern formal perturbation of the finite Gaussian problem. A prime will mean $\partial_{k_1}$, evaluated on the continuous symbol even when sampling only discrete momenta. Let $J_{\mathbf n}x=x\times\mathbf n$, so the two perpendicular components of $J_{\mathbf n}x$ are $(x^2,-x^1)$.

### Metric of the reduced log potential

On a red edge the left testing derivative of $f$ is
$$
 u_e(\mathbf n+J_{\mathbf n}x_e+x_e\times(x_e\times\mathbf n)/3)+O(|x_e|^3).
$$
For the right derivative reverse the first-order sign. The squared fine gradient is the sum of the squared left derivatives on the red links and the squared difference of the tail and head tree pullbacks, with the right derivative at the head. Indeed each eliminated tree link differentiates all paths containing it in their endpoint connectors. This remains exact in the chosen tree gauge prior to expansion. Calling the field-dependent cometric in log coordinates $G(x)$, its velocity on this covector to first order is
$$
             G(x)(u\mathbf n)=c\mathbf n+L J_{\mathbf n}x+O(|x|^2).
$$
To see the linear term, the left velocity has coefficient $(I+C A^*)D-2\operatorname{diag}(C_v C(0)^*u)$ on $J_{\mathbf n}x$. Passing from left velocity to log velocity subtracts $C_0$, giving (1). For stationary color-isotropic fluctuations with one-color covariance $S$, the expected quadratic part of the squared fine gradient per cell is
$$
       2\operatorname{Tr} D(I+AA^*)D S
                  -\tfrac43\operatorname{Tr}(D C_0 S)                \tag{3}
$$
averaged over momenta. The first term comes from the two linear transverse colors. The second is the pairing of the second-order correction with the constant derivatives, using $G(0)u=c$.

### Infinitesimal uniform twist

On the covering lattice act on each anchor by $\exp(-t l_1\mathbf n)$. The induced red link has left and right multiplications by $\exp(-t l_1\mathbf n)$ and $\exp(t(l_1+c_e)\mathbf n)$. The derivative of its log is
$$
 c_e\mathbf n+(2l_1+c_e)J_{\mathbf n}x_e
                  +(c_e/3)\,x_e\times(x_e\times\mathbf n)+O(|x_e|^3).
                                                                    \tag{4}
$$
In a **left** coarse twist the difference from this gauge motion, expressed on the untwisted coarse logs, is $-2(l_1+P)J_{\mathbf n}y$. In fact the two paths differ by conjugation at the head, so this generator of the correction is exactly linear in $y$. Multiplication by the cell coordinate in a commutator of translation-invariant operators gives $[l_1,F]=i F'$. This follows termwise on a finite stencil, and extends by differentiation to its nonsingular inverse. In particular the commutator uses actual path offsets before periodization.

These identities apply to derivatives of the local stationary equations at every momentum. To handle an inverse, conjugate the equation first, differentiate, and solve with $H^{-1}$, which gives $(H^{-1})'=-H^{-1}H'H^{-1}$. The expressions on the covering lattice can equivalently be applied on a finite torus by letting the two charged colors have twisted boundary conditions, with frequency shifted by $2t$ in the complex coordinate $x^1+i x^2$ when the homogeneous connection is untwisted. This avoids treating $l_1$ itself as periodic.

## 4. Flat coefficient

Use angular brackets below for the normalized average on the $N^4$ momenta. Put
$$
    Q=H U-U^*H-2i H',\qquad
   \mathcal A(Y)=H G H\,Y H+ H Y\,H G H,\qquad
    \mathcal B(Q)=\operatorname{Tr}(Q^*\mathcal A^{-1}Q).
$$
The flat formula is
$$
 \boxed{\displaystyle
 c_{\rm f}=\left\langle
       2\operatorname{Tr} D(I+AA^*)D K-\mathcal B(Q)
                   -4\operatorname{Im}\partial_{k_1}\operatorname{Tr}(M_0 K)
                \right\rangle .}                                   \tag{5}
$$

Here are the three contributions. With $s$ the centered score in the constant left direction, the positive weighted Laplacian $\mathcal L$ and $r=s-\mathcal L f$, completion of the square gives
$$
 \langle s,\mathcal L^{-1}s\rangle_{\nu}
       =2\,\partial_v\mathbb E_\nu f-\mathbb E_\nu|\nabla f|^2
                                +\langle r,\mathcal L^{-1}r\rangle_\nu .
$$
In this formula the test function is fixed during differentiation. On the Gaussian expansion scale $x=b^{-1/2}\xi$, the quadratic terms of (4) supply $-4\operatorname{Tr}(D C_0 K)/3$ in twice the derivative, canceling exactly the last part of (3).

There is also a change of the mean in the untwisted variables. For a neutral linear observable $f$ its first mean shift is $-\mathbb E[f(\xi)V_3(\xi,0)]$ in the coefficient of $b^{-1}$. The product Haar Jacobian in tree gauge starts at degree two. Gaussian integration by parts on the neutral leg gives (2) with the two fluctuating perpendicular colors and $y=0$. Under the twist their complex combination has covariance $2K$ at shifted momentum. Since
$$
  (\xi^1+i\xi^2)^* M_0(\xi^1+i\xi^2)=2i\,(\xi^1)^t M_0 \xi^2
$$
in real space with the skew kernel, the shifted mean coefficient per cell is the average of $-i\operatorname{Tr}(M_0 K)(k+2t\mathbf e_1)$. Differentiating, multiplying by two and reversing the sign for $c_{\rm f}$ gives the last term in (5). This is a total derivative under integration on the full momentum torus. Its finite periodic sum need not vanish. For finite twisted periods the equality uses the neutral zero-momentum covariance $K(0)$ for the tested leg, unchanged by the twist, and the shifted stencils for the two charged legs. Equivalently one expands the quasi-periodic fields on their exact shifted Fourier grids.

Finally the leading residual in the rescaled coordinates is $(\xi^1)^t Q \xi^2$. Indeed subtract the test velocity in (1) from the action-preserving lift (4), leaving $(2l_1+U)J_{\mathbf n}\xi$ to linear order. Its ordinary divergence is zero by the transverse color skew. Pairing with the Gaussian force gives the skew kernel $H U-U^*H+2[H,l_1]$. This local identity can also be obtained by expanding the force equation along the pure gauge twist on each finite stencil and then periodizing. The Haar contribution starts at higher order. The zeroth-order residual has no scalar mean. Inverting the leading Ornstein–Uhlenbeck generator on these mixed quadratic functions gives $\mathcal B(Q)$. More explicitly take $v$ such that $v^*H v=I$ and $G=v\operatorname{diag}(\ell)v^*$. The two Gaussian colors become independent unit vectors in covariance in these coordinates. Each product of coordinates in different colors has eigenvalue $\ell_i+\ell_j$. Thus
$$
       \mathcal B(Q)=\sum_{i,j}\frac{|(v^*Q v)_{ij}|^2}{\ell_i+\ell_j}.
$$
The inverse generator supplies the power $b^{-1}$. This completes (5) without a tensor of fourth-order vertices. The manipulations are Gaussian identities for perturbation coefficients. The expansion is not an estimate for the inverse generator in other wells.

## 5. Classical thermal correction

Fix $k\ne0$. Define the scalar-to-red column $d_r=(1-e^{ik\cdot d_e})_e$, $p_r=(1+e^{ik\cdot d_e})_e$ and the row
$$
       \psi=-2e^{-ik_1}\mathbf e_1^t/(d^*d),\qquad
       T=2i R'+U R-2R P+d_r\psi .
$$
The identity in this convention is
$$
 \boxed{\begin{split}
       d_{\rm t}&=\left\langle 2\operatorname{Re}
              \operatorname{Tr} W(E_0+E_1+E_2+E_3)\right\rangle,\\
       E_0&=-R^*D(I+AA^*)D R,\qquad E_1=T^*G^{-1}T,\\
       E_2&=2(-i M_c'+M_c P-P M_c),\\
       E_3&=2R^*D p_r\psi+4(d^*d)\psi^*\psi .
 \end{split}}                                                       \tag{6}
$$
Set the integrand at zero to zero and use the same divisor $N^4$.

To verify (6), let $X(y)$ be the classical red minimizer with $X'(0)=R$. The input velocity along the constant left twist must be corrected by a gauge tangent. Its first-order failure of transversality is $2e^{-ik_1}J_{\mathbf n} y_1$ by differentiating the incoming adjoint transport. Add the gauge variation generated by $\psi J_{\mathbf n} y$. This gives first-order input change $d\psi J_{\mathbf n} y$. Use the full gauge action for this generator, with unimportant higher-order choices of the transverse representative. The zeroth-order output squared speed is four, and its first variation in input direction is four times that of the squared input norm. Indeed $R(0)^* u=4\mathbf e_1$. Thus when subtracting four times the squared input norm the unspecified second-order velocity cancels. Only the nonzero-momentum projection convention is being used, without any assertion about the true lowest mode on an interacting coarse ensemble.

Compute the output speed by completing the square in the cometric,
$$
   \dot X^*G(X)^{-1}\dot X
      =2u\mathbf n\cdot\dot X-(u\mathbf n)^*G(X)(u\mathbf n)
          +(\dot X-G(X)u\mathbf n)^*G(X)^{-1}(\dot X-G(X)u\mathbf n).
$$
The linear part of $\dot X$ before the gauge correction is $(2iR'+C_0R-2RP)J_{\mathbf n} y$ by (4) applied to the stationary equation. The correction adds $d_r\psi J_{\mathbf n}y$. Subtracting the test velocity gives $T J_{\mathbf n}y$, yielding $E_1$ in (6). Twice the quadratic log term of (4) cancels the last term of (3) with $S=R W R^*$, leaving $E_0$.

The quadratic response of $u\cdot X$ to its two perpendicular coarse arguments is the bilinear $M_c$ of (2). Apply the generator $-2(l_1+P)J_{\mathbf n}$ to those arguments. The two terms, averaged against $W$, give $2\operatorname{Tr} W [M_c,l_1+P]$ before doubling for the paired derivative. This gives $E_2$. In the gauge variation on a red link, the log velocity linear in both background and gauge parameter $\zeta$ is $-X_e\times(\zeta_{\rm left}+\zeta_{\rm right})$. Pairing with the test direction and using $\zeta=\psi J_{\mathbf n}y$ yields the $2R^*D p_r\psi$ term after including the two transverse colors and the exterior factor two. The change of input squared norm is minus the squared norm of the first-order gauge correction by the horizontal equation, giving the last term of $E_3$. The output at zero has no linear change for a nonzero background momentum, so the subtraction is also the quadratic change of the speed ratio. This proves (6).

## 6. Direct enclosures for all momenta through side six

The resulting bounds on these explicitly specified contractions are as follows. Numbers shown carry absolute error less than $10^{-12}$. The last column subtracts $44\log 2/(3\pi^2)$ before display rounding.

| $N$ | $c_{\rm f}$ | $d_{\rm t}$ | $c_{\rm p}$ | Margin |
|---:|---:|---:|---:|---:|
| 2 | 1.931153329852 | 1.313161813562 | 0.617991516290 | −0.412055711043 |
| 3 | 1.944524912484 | 0.944408748092 | 1.000116164392 | −0.029931062941 |
| 4 | 1.940292312749 | 0.918455236378 | 1.021837076371 | −0.008210150962 |
| **5** | **1.939436277003** | **0.906366860496** | **1.033069416507** | **+0.003022189175** |
| **6** | **1.939442484038** | **0.903450197420** | **1.035992286617** | **+0.005945059285** |

Thus a finite crossing is already demonstrable for the *formal projected* coefficient. In particular the side-five and side-six values require no Richardson fit. This is different from a thermodynamic-limit estimate or an estimate on the spectral Rayleigh quotient of the physical low modes.

The [replay](scripts/wilson_sym19_loop.py) constructs all stencils and $z$ over the rationals. It then uses complex balls at each individual root of unity, including all $2^4+3^4+4^4+5^4+6^4=2274$ momenta. At the nonzero momenta use $W=(H_c+P_d)^{-1}-P_d$, $P_d=dd^*/(d^*d)$. This avoids selecting a polarization near a degeneracy. A double precision guess $Y$ for $\mathcal A^{-1}Q$ has no accuracy requirement. With $R_0=Q-\mathcal A Y$ the bound used is
$$
  \mathcal B(Q)=
       \operatorname{Re}\operatorname{Tr}((Q+R_0)^*Y)+\mathcal B(R_0),
 \qquad 0\le\mathcal B(R_0)\le\tfrac12\|K\|_{\rm F}^3\|R_0\|_{\rm F}^2 .
$$
Indeed $G\succeq I$ and $\mathcal A$ as a self-adjoint map on matrices has lower bound $2\lambda_{\min}(H)^3$. All signs and displayed rounding intervals are tested with balls against the [record](data/wilson_sym19_loop.json). The first command replays it. The last command is a faster, symmetry-reduced floating diagnostic only.

~~~sh
python3 -B scripts/wilson_sym19_loop.py
python3 -B scripts/wilson_sym19_loop.py --bits 208
python3 -B scripts/wilson_sym19_loop.py --float-grid 5 6 12 24 36
~~~

On the larger numerical grids the projected differences at $N=12,24,36$ were approximately $1.03916733,1.03958402,1.03964748$. Only the finite cases in the table are enclosed here. In particular the singular thermal term at the origin requires its own error analysis. The Ward identity at the trivial connection says nothing about how the measure or the relevant gradient changes after a step. See also the [independent discussion of Langevin time](WILSON_LANGEVIN_TIME.md).

The 160- and 208-bit replays agreed on the displayed record. The [Lean calculations](UnifiedTheory/Audit/WilsonSym19Loop.lean) and [axiom checks](scripts/CheckWilsonSym19Loop.lean) cover 15 algebraic and numerical lemmas. They include the real Hilbert space residual identity, the rational infrared bound and the signs through side six from the indicated intervals for $c_{\rm f},d_{\rm t}$, with a bound for the threshold derived in Lean. The Ward derivation and the computed input intervals are external. The [bound on repeated lifts](WILSON_LIFT_BUDGET.md) explains a further test for an interacting use of the coefficient.
