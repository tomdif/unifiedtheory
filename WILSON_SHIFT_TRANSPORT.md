# Moving both cuts in the Wilson sign test

31 December 2026 · Proof for review · [One shift, §§7–10](WILSON_ONE_SHIFT.md#7-a-fixed-contraction-on-two-cuts) · [Checks](scripts/check_wilson_shift_transport.py) · [Record](data/wilson_shift_transport.json)

## 1. What can be estimated on the actual cylinders

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson measure with probability Haar, link metric the round metric on unit quaternions, and coefficient $\beta>0$ multiplying the plaquette half-trace. Keep all the conventions of the [one-shift argument](WILSON_ONE_SHIFT.md), in particular the positive symmetric Wilson transfer $Q$ in Perron units, $K=Q^D$, $e=L/2$, $s=e-D>0$, and $f=P_-Q^s$ for the half-period shift $H$. Both choices of the commuting projection $J$ there are allowed. Assume $D\ge2$ and $f\ne0$. The norms of kernels below are Hilbert–Schmidt. Write $f=f_+-f_-$ for its pointwise positive and negative parts, $G=|f|$, and
$$
  \omega=\frac{\langle Kf_+,Kf_-\rangle}{\|Kf_+\|^2},\qquad
  \mathcal C=\frac{\|Kf\|^2}{\|f\|\,\|K^2G\|}.
$$

We prove two alternative tests for the overlap. Both allow moving the two cuts simultaneously. One uses a change of measure between positive outputs, the other only checks how often the known sign changes under a prescribed motion. On the middle slices the elementary action cost is at most
$$
                   9\beta\sum_{\rm moved\ links}|\xi_l|^2            \tag{1}
$$
for link rotations by $\exp\xi_l$, with a separate Jacobian term for motions depending on the moving coordinates. A rotation of one spatial direction can be continued through the cylinder. Then (1) can be replaced by the energy of a time profile plus a spatial term involving parallel transport. This is a change of experiment from [the fixed-endpoint estimate (15)](WILSON_ONE_SHIFT.md#10-a-wilson-bound-for-paired-bridges). A quadratic bound for the conditional laws at arbitrary prescribed endpoints does not follow.

In particular a positive probability of changing the sign on the original $f^2/\|f\|^2$ law at bounded cost forces $\mathcal C$ away from one. Together with sublinear even trace curvature this would give a gap by [the curvature bound (13)](WILSON_ONE_SHIFT.md#9-only-curvature-of-the-even-trace-is-needed) and its hypotheses. We have no proof of that crossing probability or the curvature bound on the refining trajectory. All transport bounds here are finite.

## 2. Splitting the physical distance between the two cuts

Choose any $d_1,d_2\ge1$ with $d_1+d_2=D$. Set
$$
        A_\pm=Q^{d_1} f_\pm Q^{d_2},\qquad p_\pm=A_\pm^2/\|A_\pm\|^2,
$$
with squares pointwise. These kernels are positive. Translation of the first coordinate by $H$ interchanges them, so their norms agree. The difference is **exactly** $Kf$, since $f$ commutes with $Q$. The sum satisfies
$$
              \|Q^{d_1}GQ^{d_2}\|^2\le\|KG\|^2 .                  \tag{2}
$$
Indeed in a real transfer eigenbasis use
$\lambda_i^{2d_1}\lambda_j^{2d_2}\le(d_1/D)\lambda_i^{2D}+(d_2/D)\lambda_j^{2D}$ in the squared norm. Symmetry of $G$ makes both sums the same. Therefore
$$
 \boxed{\displaystyle
 H(p_+,p_-)=
   \frac{\|Q^{d_1}GQ^{d_2}\|^2-\|Kf\|^2}
        {\|Q^{d_1}GQ^{d_2}\|^2+\|Kf\|^2}
       \le\omega .}                                                \tag{3}
$$
Here $H(p,q)=\int\sqrt{pq}$ denotes affinity, distinct from the spatial shift. A lower bound for this split experiment suffices. No common unobserved cut has to be held equal in a coupling.

For either sign there is a full path law $\mu_\pm$ with middle cuts $(X_1,X_2)$ of density $p_\pm$. Take two Wilson cylinders of lengths $2d_1,2d_2$. At their corresponding left ends $(u_1,u_2)$ insert $f_\pm(u_1,u_2)$ and at the right ends $(v_1,v_2)$ insert $f_\pm(v_1,v_2)$. Each cylinder has the ordinary spatial half weights at the ends, full interior spatial weights and ordinary temporal faces. Integrating the two halves gives the pointwise square of $A_\pm$. In particular the exponent inside the cylinders is precisely the original Wilson action. The end insertions may vanish and will never be differentiated. On the cut space, $p_\pm$ are smooth and strictly positive by the free steps on both sides.

## 3. A change of measure with quadratic action cost

On either path law take an invertible change $T$ fixing the two ends of each cylinder and all time links, moving interior spatial links by
$$
                  U_l\longmapsto U_l\exp \xi_l(U),
$$
where $\xi_l$ is imaginary quaternion valued. Require that on the two middle cuts this induces a map $T_0$ of those cuts alone. Constants and independent randomized choices of maps are allowed. We first use smooth diffeomorphisms in the changed links, conditional on the others. Write $J_T$ for the positive absolute Jacobian in product Haar and $\operatorname{div}\xi$ for the divergence of the field with components $U_l\xi_l$, in the same variables. The logarithmic Jacobian is taken at the input.

For the part $\Phi$ of the log weight depending on the changed links, let $U(t)_l=U_l\exp(t\xi_l(U))$, freezing the velocities at the input. Suppose a nonnegative function $E(U)$ bounds the remainder
$$
             \Phi(U)-\Phi(U(1))+
                      \left.\frac{d}{dt}\Phi(U(t))\right|_{0}
                            \le E(U).                               \tag{4}
$$
For either sign, change variables on the path and integrate the linear term by parts to obtain
$$
 \boxed{\displaystyle
  D_{\rm KL}((T_0)_\#p_\pm\Vert p_\pm)
     \le D_{\rm KL}(T_\#\mu_\pm\Vert\mu_\pm)
     \le \mathbb E_{\mu_\pm}
                 [E+\operatorname{div}\xi-\log J_T].}              \tag{5}
$$
In fact the path divergence is the expectation of $\Phi(U)-\Phi(U(1))-\log J_T$. The derivative in (4) has mean $-\mathbb E\operatorname{div}\xi$. Marginalization gives the first inequality. There are no end likelihood or partition terms. If only the middle links move, (1) supplies $E$. For each face the absolute second derivative of its half-trace along the geodesic is at most $(\sum_{l\in p}|\xi_l|)^2$, using the derivative norms $|\xi_l|,|\xi_l|^2$ of a link or its inverse and multilinearity. Four spatial faces through a spatial link have at most four moving factors each and the two temporal faces one each. Taylor's integral gives $(16+2)\beta/2$ in (1). This count is independent of volume.

A useful special case is a translation of a subset of middle links with increments depending only on the links left fixed. This has zero divergence and $J_T=1$, with arbitrary measurable dependence on the fixed data. More generally one can apply (5) conditionally at those data. If the map is a mixture chosen by independent randomization, use convexity of relative entropy for its marginal law. The proof allows using frames defined by the fixed links and changing representatives by vertex gauges in testing the final overlap, since both $p_\pm$ and the sign are gauge invariant. Any data-dependent change to a moving frame in a change of variables still requires the actual Jacobian.

Take separate such maps for the two signs. Write $R_\pm$ for the resulting middle laws and $E_\pm$ for their respective upper bounds in (5). For $\alpha=\int\min(dR_+,dR_-)>0$, with the binary entropy $h_2(t)=-t\log t-(1-t)\log(1-t)$, one has
$$
 \boxed{\displaystyle
       \omega\ \ge\
       \exp\!\left(-\frac{E_++E_-+2h_2(\alpha)}{2\alpha}\right).}   \tag{6}
$$
Indeed use the probability $\nu=\min(dR_+,dR_-)/\alpha$. For either sign, splitting $R_\pm$ into the common part and the rest gives
$\alpha D_{\rm KL}(\nu\Vert p_\pm)\le D_{\rm KL}(R_\pm\Vert p_\pm)+h_2(\alpha)$. This is the chain rule with the binary component label, whose mutual information is at most its entropy. Jensen under $\nu$ bounds the affinity in (3) below by the exponential of minus half the sum of the two divergences. The same proof after passing to gauge orbits allows $\alpha$ to be computed on orbit space. The original affinity is unchanged there since both densities are constant on each orbit relative to the common invariant reference.

## 4. Detecting a sign change without transporting the two laws onto each other

Let $\mu$ be the equal mixture of $\mu_+,\mu_-$ and let $\sigma$ be its component label. The Bayes decision from the middle cuts is
$$
         S(X_1,X_2)=\operatorname{sgn} (Kf)(X_1,X_2),
$$
using $+1$ on ties. This follows from $A_+-A_-=Kf$ and positivity. Its error $p$ is half the integral of the minimum of $p_\pm$, so $p\le\omega/2$ by (3).

Use the same full path in both comparisons below. Let $T_\pm U$ be the two changes $U_l\mapsto U_l\exp(\pm\xi_l(U))$. They fix the ends and label. Here the two map signs refer to directions of motion and are independent of the component notation. Each map must be an admissible change of variables, with Jacobians $J_\pm$. For this test the middle motion may depend on the whole cylinder. Suppose
$$
  \Phi(U)-\tfrac12\{\Phi(T_+U)+\Phi(T_-U)\}\le E(U),\qquad
  w(U)=\min\{1,\sqrt{J_+J_-}\,e^{-E(U)}\}.                         \tag{7}
$$
Using (1) suffices for middle motions, by averaging (4) with both signs. Write $S(U)$ for the middle decision. Then
$$
 \boxed{\displaystyle
       z:=\mathbb E_\mu[w\,\mathbf1_{\{S(T_+U)\ne S(U)\}}]
                   \le p+\sqrt p,\qquad
              \omega\ge 2\left(\frac{\sqrt{1+4z}-1}{2}\right)^2.}  \tag{8}
$$
To prove this, the part with $S(U)\ne\sigma$ costs at most $p$. On the other part of a change we have $S(T_+U)\ne\sigma$. The weighted input density in (7) is at most the geometric mean of the two pulled-back path densities, including the Jacobians. Integrating over the latter event and using Cauchy–Schwarz costs at most $\sqrt p$ since $T_+$ changes variables to an error and the second pulled-back density has mass one. The argument includes the label in the reference. It also allows a random choice of paired maps independent of the field, by averaging. In particular a change probability $\delta$ on a region with $J_+J_-=1$ and $E\le B$ gives $\omega\ge\delta^2 e^{-2B}/2$.

### A test on the original squared odd kernel

There is a related variant in which the sign is $\operatorname{sgn} f$ and the cut law can be $q=f^2/\|f\|^2$. Use the same two cylinders with **twice** the lengths of §2 and end weights $G$ instead of the two component weights. Write $R=Q^{2d_1}G Q^{2d_2}$ and $\nu$ for this normalized path law. The middle density is $R^2/\|R\|^2$. Take the label $\sigma=\operatorname{sgn} f(u_1,u_2)$ at the left ends. Its conditional mean given the middle cuts is $(K^2 f)/R$, since the signed insertion on the left is $f$. Write $S=\operatorname{sgn} f$ on the middle cuts. Then
$$
 \mathcal C\ \le\
 \frac{\langle f,K^2 f\rangle}{\|f\|\,\|R\|}
     =\mathbb E_\nu\left[\frac{|f|\|R\|}{R\|f\|}S\sigma\right]
     \le \sqrt{\Pr_\nu(S=\sigma)} .                               \tag{9}
$$
The first inequality is (2) with doubled times. The last drops the negative term and uses Cauchy–Schwarz and unit second moment of the displayed nonnegative multiplier. Its mean is the affinity with $q$, also at least $\mathcal C$. Thus the error is at most $1-\mathcal C^2$ and the total variation distance of the middle law from $q$ is at most $\sqrt{1-\mathcal C^2}$.

Use (7) with the doubled cylinders. If the resulting weighted change test depends only on the two middle cuts, put
$$
         z_0=\mathbb E_q[w\,\mathbf1_{\{S(T_+U)\ne S(U)\}}].
$$
Then
$$
             z_0\le 1-\mathcal C^2+2\sqrt{1-\mathcal C^2},
     \qquad \boxed{\displaystyle \mathcal C\le\sqrt{1-z_0^2/9}.}   \tag{10}
$$
Indeed the proof of (8) needs only the preserved label and its error probability. Apply it to $\nu$ and pay the total variation bound once. For example one may test a family of translations depending on unmoved links of both middle cuts with $\sum |\xi_l|^2\le B/\beta$ using $w=e^{-9B}$. If the changes reach probability $\delta>0$ along a cofinal sequence, $\mathcal C\le\sqrt{1-\delta^2 e^{-18B}/9}$. With the even curvature assumption this would meet the mass test. For arbitrary full-path motions the first inequality in (8) is still available directly on $\nu$ with $p\le1-\mathcal C^2$.

## 5. A time profile with covariant spatial cost

Here are replacements for the elementary estimate (1). The formulas can be used on either or both cylinders with their respective lengths. The same spatial direction can be chosen on both, or the choices can differ. Use one cylinder of times $-d,\ldots,d$. Move links of a single spatial direction $j$ only, fixing both ends and all other links. Denote a positive $j$-link by $e$, and give it a right increment $\xi_e$, zero on the ends. A face in directions $j,\alpha$ has word
$$
                  X_e\,R\, X_{e+\alpha}^{-1}L^{-1},
$$
where $R$ joins the heads and $L$ joins the tails. The other two links are fixed. Put $A=\xi_e$, $B=\operatorname{Ad}_R\xi_{e+\alpha}$ and $Z=R X_{e+\alpha}^{-1}L^{-1}X_e$. Its half-trace along the motion is exactly
$$
                   W(t)=\Re\{\exp(tA)\exp(-tB)\,Z\}.
$$
There is no commutativity assumption on the parallel transports. One admissible cost in (7) is
$$
 \boxed{\displaystyle
   E=\frac{\beta}{2}\sum_{j\alpha\ {\rm faces}}
                \left(|A-B|^2+2|\Im Z|\,|A\times B|\right).}        \tag{11}
$$
Indeed
$$
 \frac{W(1)+W(-1)}2
   =\left(1-\tfrac12|\exp A-\exp B|^2\right)\Re Z
       +\operatorname{sinc}|A|\operatorname{sinc}|B|\,
                                (A\times B)\cdot\Im Z .
$$
Use $|\exp A-\exp B|\le|A-B|$, obtained by integrating the derivative of the matrix exponential or along the line segment. The second term is essential if the two generators are not parallel. For any $\epsilon>0$ the summand in (11) is at most
$$
    (1+\epsilon)|A-B|^2+
       \epsilon^{-1}(1-W(0)^2)\min(|A|^2,|B|^2).
$$
The squared sine here belongs to the original path at the input of the change of variables.

For (4)–(5) one may always replace $|\Im Z|$ in (11) by $1$. In fact
$$
 W''(t)=\Re\{\exp(tA)(-|A-B|^2-2A\times B)\exp(-tB)Z\}.
$$
Taylor's integral bounds the one-sided remainder by $(|A-B|^2+2|A\times B|)/2$. This latter cost also serves in (7), and its coefficients can be chosen using only the fixed links and the two middle cuts.

### Transporting the middle increment in a common frame

Prescribe the middle increments $\zeta_e$ on the $j$-links of time zero and let $N^2=\sum_e|\zeta_e|^2$. If $N=0$ leave the cylinder alone. Extend the array both ways by parallel transport through the **time links at the heads**, so $\zeta_{t,e}=\operatorname{Ad}_{R_{t,e}}\zeta_{t+1,e}$ on a temporal face. This is a recursion on an interval with the initial vector specified in the middle. It is an isometry at every site. Equivalently it sets those time connections to identity in the working frames. All coefficients below are gauge covariant if the middle increments transform by the adjoint at the corresponding head.

Set $\xi_{t,e}=a_t\zeta_{t,e}$ with $a_0=1$, $a_{-d}=a_d=0$. At time $t$ use
$$
 \lambda_t=\frac1{N^2}\sum_{\text{spatial }j\alpha\text{ at }t}
       \big(|U-V|^2+2|U\times V|\big),\qquad
 U=\zeta_{t,e},\quad V=\operatorname{Ad}_R\zeta_{t,e+\alpha}.
$$
The temporal cross products vanish. Thus an admissible cost in **both** estimates is
$$
 \boxed{\displaystyle
     \frac{\beta N^2}{2}
      \left(\sum_{t=-d}^{d-1}(a_{t+1}-a_t)^2+
                   \sum_{t=-d+1}^{d-1}\lambda_t a_t^2\right).}    \tag{12}
$$
For the two-sided test one may charge a smaller cost with the $|\Im Z|$ factors put back on the spatial faces, after fixing a legitimate change of variables.

Here is the Jacobian detail for choosing a profile. The $\lambda_t$ as written use only the middle increments and links of the other directions. They use **none** of the off-center links being moved. Thus choose the minimizing profile for (12) on each realized array. Conditional on the other directions, first apply the two middle maps and then the remaining translations determined by the original middle cuts, recoverable by inversion. The product Jacobian equals the Jacobian of the middle maps and the divergence in (5) is the middle divergence. For measurable dependence of the other translations on the middle cuts this follows just by iterated Haar changes of variables and integration by parts separately in each changed coordinate. In (5) the middle maps must still depend only on the middle cuts. In (7) a dependence on the other fixed links is allowed as well. Minimizing with the realized interior $|\Im Z|$ inserted without a new Jacobian argument would not be justified.

### The size of the resulting energy

If $\lambda_t\le\lambda$ for all interior times, the minimum in parentheses in (12) is at most
$$
     2\sinh(\nu)\coth(d\nu),\qquad \cosh\nu=1+\lambda/2,             \tag{13}
$$
with limit $2/d$ at zero. For constant potential the exact minimizer is $a_t=\sinh((d-|t|)\nu)/\sinh(d\nu)$ or $1-|t|/d$ at zero. Substitute the recurrence at the interior points other than zero, leaving $2+\lambda-2a_1$ for the energy. Since $e^{2d\nu}-1\ge d(e^{2\nu}-1)\ge2d\sinh\nu$, a convenient upper bound in (13) is $2/d+2\sqrt{\lambda+\lambda^2/4}$. One can always choose to move only the middle slice if its direct cost is better.

For example if the covariant sum of squared spatial differences divided by $N^2$ is at most $\gamma$ at every time, take $\lambda=\gamma+2\sqrt{2\gamma}$ by Cauchy–Schwarz. There are two other spatial directions, hence $\sum|U|^2=2N^2$ in the cross-term estimate. If all corresponding pairs commute take $\lambda=\gamma$. In a parallel direction the cost is exactly bounded by $\beta N^2/d$. These statements calculate the price **if** the indicated directions are available. Existence of low-cost motions that actually change the decision remains the substantive Wilson issue. No low eigenvalue of a sampled covariant Laplacian is presumed.

## 6. The original bridge with prescribed ends

One can also apply the paired change to the exact experiment in [§10 of the one-shift argument](WILSON_ONE_SHIFT.md#10-a-wilson-bound-for-paired-bridges). Here the normalization penalty remains explicit. For one cylinder of length $2D$, define $\widehat T(u,v)$ as the raw path integral at its prescribed ends with **both endpoint spatial actions omitted**. It is proportional to $Q^{2D}(u,v)$ divided by the two spatial half weights. Keep the actual midpoint law $B_{uv}$ there. Use independent gauges at each of the four ends as desired. These changes preserve each $\widehat T$ and the midpoint laws, by changing the time links at those ends.

Take two sets of ends $u_\pm,v_\pm$ and choose middle representatives $\bar u,\bar v$ link by link so $u_{\pm,l}=\bar u_l\exp(\pm\xi_l)$, and likewise for $v$, using shortest arcs. Let $r_l$ be the chord between the two original values in a slot at either end after these gauges. Then
$$
 \boxed{\displaystyle
 H(B_{u_+,v_+},B_{u_-,v_-})
 \ge \frac{\widehat T(\bar u,\bar v)}
           {\sqrt{\widehat T(u_+,v_+)\widehat T(u_-,v_-)}}
       \exp\!\left[-\beta\sum_l
                      \left(1-\sqrt{1-r_l^2/4}\right)\right].}       \tag{14}
$$
Indeed with the interior variables fixed each affected temporal face is linear in just its own endpoint quaternion. Averaging the two quaternion values gives the chosen representative times $\cos|\xi_l|=\sqrt{1-r_l^2/4}$. The mean of the two actions is therefore bounded below by the action at the middle representatives minus the displayed exponent cost. Integrate the geometric mean of the two full path densities and marginalize to the middle cut. The argument works also for antipodal slots with an arbitrary midpoint on a shortest arc. The charge per slot is at most $\beta r_l^2/4$, and is asymptotic to $\beta r_l^2/8$ for small $r_l$.

If moving only the same direction $j$ at both ends, one may replace the exponential in (14) by the expectation of $e^{-E}$ under the cylinder with ends $\bar u,\bar v$. Use (11) on the faces retained on each half, now transporting the prescribed signed displacement **from the end down to zero at the middle cut**. The corresponding maps identify the central path space with the two prescribed path spaces by changing the endpoints and translating the interior links. Their Wilson densities are compared by (11). The interior Jacobian is one for profiles chosen using only the fixed links. Both maps leave the midpoint fixed, so the same geometric-mean calculation applies conditionally on this cut. For the constant potential upper bound, omitting the endpoint spatial cost, the minimized expression in parentheses for each half is $1-\sinh((D-1)\nu)/\sinh(D\nu)=\sinh(\nu)\coth(D\nu)-\lambda/2$, with zero-potential value $1/D$. This follows by the same recurrence, now with just one neighboring time at the moving end. Formula (14) and the original hyperbolic-cosine estimate can be maximized pointwise. The normalization ratio in (14) can be small. It cannot be dropped merely because the boundary fields are joined by shortest arcs.

## 7. Adaptive rotations without a volume factor

For a concrete regularity condition, allow a smooth middle velocity $\xi$ depending on all moving middle links. Write $M=D\xi$ in the product of the left-invariant orthonormal frames $U_l e_a$ for the imaginary quaternion units $e_a$. Suppose $\|M\|_{\rm op}\le\alpha<1$ everywhere, with other links treated as parameters. Then each $T_\pm$ on the moving middle links is a diffeomorphism and
$$
 \boxed{\displaystyle
   |\pm\operatorname{div}\xi-\log J_\pm|
        \le \sqrt2\,\|\xi\|\,\|M\|_{\rm HS}
                       +\frac{\|M\|_{\rm HS}^2}{2(1-\alpha)}=:B.}   \tag{15}
$$
In particular one can add $B$ to the action cost in (5) and take the weight $w=e^{-E-B}$ in (7). With (1) and $\beta\ge1$ the total is bounded by
$$
      10\beta\|\xi\|^2+
               \left(\tfrac12+\frac1{2(1-\alpha)}\right)
                              \|M\|_{\rm HS}^2.
$$
The profile extension in §5 leaves this Jacobian charge at the middle only.

To verify the assertion, solving $T_\pm U=Y$ is the fixed point problem $U=Y\exp(\mp\xi(U))$ entrywise. The right hand side is $\alpha$-Lipschitz in the product geodesic metric. In fact the derivative of the quaternion exponential in an invariant frame is an average of orthogonal adjoint maps, so its norm is at most one. Completeness gives a unique solution. For the Jacobian, factor out the right translation by $\exp(\pm\xi_l)$ at the point of differentiation. The remaining derivative matrix is $I\pm L_\pm M$, where the diagonal blocks of $L_\pm$ are
$$
                   \int_0^1\operatorname{Ad}_{\exp(\pm t\xi_l)}\,dt .
$$
These are contractions. Thus the determinant is positive, and invertibility of the derivative gives a smooth inverse. Also $\|L_\pm-I\|_{\rm HS}\le\sqrt2\,\|\xi\|$ by integrating the bound $2\sqrt2\,t|\xi_l|$ for the Hilbert–Schmidt displacement of a rotation through $2t|\xi_l|$. Finally $\operatorname{div}\xi=\operatorname{tr}M$ since the invariant frame fields preserve Haar measure. In the trace series for the log determinant, the linear term differs from $\pm\operatorname{tr}M$ by at most $\sqrt2\|\xi\|\,\|M\|_{\rm HS}$. For each term of degree $j\ge2$, use $|\operatorname{tr}N^j|\le\|N\|_{\rm HS}^2\|N\|_{\rm op}^{j-2}$ with $N=\pm L_\pm M$, and sum the geometric majorant. This proves (15).

## 8. Checking the bounds

~~~sh
python3 -B -W error scripts/check_wilson_shift_transport.py | diff -u data/wilson_shift_transport.json -
~~~

The checks use finite symmetric transfers with a commuting free involution, noncommuting quaternion face words, finite Dirichlet problems and adaptive Jacobian matrices. They test signs, normalizations and the energy estimates. They do not certify an overlap bound on the refining Wilson measure.
