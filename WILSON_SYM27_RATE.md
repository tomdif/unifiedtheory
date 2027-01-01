# The rate of approach of the flux coefficient

23 December 2026 · Research proof for review · [Logarithmic coefficient](WILSON_SYM27_BETA.md) · [Cubic interpolation](WILSON_SYM27_CUBIC.md) · [Route C, Wave 20](mass_gap_swarm_20261221/route_c_crossover/WAVE20_UNIVERSAL_AF_LIMIT_AND_CLAMPED_GRID_AUDIT.md) · [Route D, Wave 19](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE19_CLOSING_UV_LOCAL_BETA_AND_SLICE_BRIDGE.md)

## 1. Result

For a fixed finite penalty $\alpha\ge4$ the arguments below strengthen the geometric estimate in [§8 of the running calculation](WILSON_SYM27_BETA.md#8-convergence-of-the-individual-increments) to
$$
 \boxed{\displaystyle
    |c_{j+1}-c_j|+
     \left|\Delta b_j-\frac{11}{3\pi^2}\log2\right|\le C(j+1)4^{-j}.}  \tag{1}
$$
They need the classical Hessians in a constant abelian background through two derivatives in flux. There is no assumption of universality of a finite difference between blocking prescriptions. The constant is existential. In particular (1) says nothing quantitative about a specified threshold like $j=6$.

For comparison §§5–6 compute the massive background-field reference with the **actual Wilson Hessian**. Its first six steps in the indexing of Route D give about $1.80002611$, while the constant-spin lattice model gives $1.78924876$. Both have the same asymptotic coefficient with errors $O((j+1)4^{-j})$. These reference increments are not the sym27 Schur increments. Combining their asymptotics with (1) gives convergence of the difference of the **accumulated** decrements to a finite scheme constant with this error rate.

## 2. Cubic differences

Use $S_j=S_j^+$ for the positive reference actions and let $D_j$ be the cubic term of $A_j-S_j$, with $A_j$ the actual regular stationary action. The following facts are proved in the [cubic calculation, §§4–6](WILSON_SYM27_CUBIC.md#4-a-three-curl-division-lemma-in-four-dimensions). The cubic is a translation-invariant trilinear on link differences with a three-curl representation. Write $T_i=T_{i,1}$ for the flat linear interpolation from output links to input links at step $i$. Then
$$
            D_{i+1}=B_i+D_i\circ T_i.
$$
Here $B_i$ is the source cubic of the reference stationary value minus $S_{i+1}$, and $\circ$ applies the interpolation on all three arguments. The $D_i$ have bounded three-curl representation norms at a fixed positive exponent. Also $B_{i+1}-B_i$ and $T_{i+1}-T_i$ are $O(4^{-i})$ in fixed exponential norms, using the same tree for both linear interpolations. For $T$ this follows by the difference of inverses of the uniformly positive flat tree pivots, the [flat precision estimate](WILSON_SYM27_LOCALITY.md#1-result) and the fixed pin. Interpolations from different gauges give the same result on curls. All statements concerning $D_i$ can equally be read as bounds on one choice of representative.

Subtract the recursions at $i$ and $i+1$. With $C_i=D_{i+1}-D_i$ this gives
$$
   C_{i+1}=C_i\circ T_i+G_i,\qquad
   G_i=B_{i+1}-B_i+D_{i+1}\circ T_{i+1}-D_{i+1}\circ T_i .             \tag{2}
$$
The difference in the last two terms is $O(4^{-i})$ in an exponential link trilinear norm. Telescope over the three legs. Each term has one interpolator difference and uniformly bounded remaining kernels. The fixed number of convolution and reanchoring operations keeps a positive exponent. Moreover both terms annihilate gradients in any slot because each interpolator maps coarse gradients to fine gradients. Thus the [three-slot division](WILSON_SYM27_CUBIC.md#4-a-three-curl-division-lemma-in-four-dimensions) gives a three-curl representation for $G_i$ of size $C4^{-i}$ on a smaller common exponent.

Unroll (2). A source of age $h$ is transported through $h$ successive flat interpolations on all legs. This product on curls is the single interpolation for that whole stack. The bound [(2) of the cubic proof](WILSON_SYM27_CUBIC.md#1-statement) is $C4^{-h}$ including the sum over all the fine bases. Therefore, on a fixed exponent,
$$
          \|C_j\|_{\rm three\ curls}\le C4^{-j}
                         +C\sum_{i<j}4^{-i}4^{-(j-1-i)}
                        \le C'(j+1)4^{-j}.                            \tag{3}
$$
The constants in the transport bound are paid once per source. This is the origin of the polynomial factor in this proof.

Let $\mathcal C_j$ be an invariant nonlinear lift of $C_j$ with the same bound at a smaller exponent. To construct one, average the representative over simultaneous color rotations. An invariant trilinear on real adjoint $SU(2)$ vectors is a multiple of the alternating product. For example the half turns about the coordinate axes force three different indices, and quarter turns give the alternating signs. Implement this product by the real part of three imaginary quaternions, transporting the second and third faces to the first by shortest paths. This is the construction in [§6 of the cubic proof](WILSON_SYM27_CUBIC.md#6-a-limit-and-a-global-smooth-extension-of-the-cubic). Average also over lattice symmetries with shifted face bases. The cubic term is unchanged. Exponential summability and (3) bound the result and any fixed number of its derivatives on a common smaller regular neighborhood.

## 3. The remaining second flux coefficient

Set $a_i=(i+1)4^{-i}$ and
$$
  L_i=S_{i+1}-S_i+\mathcal C_i,\qquad
  R_i=A_{i+1}-A_i-L_i .
$$
All derivatives of $R_i$ at identity through order three vanish. For an action $F$ write $\mathbf Q(F;B)$ for its left Hessian at the constant flux of [the gauge comparison, §2](WILSON_SYM27_BETA.md#2-stationary-background-and-hessians). Use phased coefficients throughout, taking each charge separately. Every action just defined is gauge invariant and stationary there. Indeed the rotation and closed-word test in that proof applies termwise. There is a common exponential estimate
$$
 \begin{aligned}
        [B^r]\mathbf Q(L_i;B)&=O(a_i),\qquad r=0,1,2,\\
        \mathbf Q(R_i;B)&=B^2 Y_i+O_i(B^3).                            \tag{4}
 \end{aligned}
$$
For the first assertion apply (3) and the exponential difference bound for $S_i$. For the second use the zero derivatives through order three. More explicitly, for any two fixed link positions the derivative in $B$ of the Hessian at zero is a sum of the third variation against the link angles of the symmetric gauge, with chart terms involving lower variations. The linear growth of those angles is harmless by exponential locality at the fixed positions. The derivative of the removed endpoint phase also multiplies the zero Hessian. The resulting equalities are coefficientwise on the cover. Uniform locality of the flux derivatives themselves follows from [the word argument with phases](WILSON_SYM27_BETA.md#3-traces-with-magnetic-translations).

Let $d$ denote the ordinary link curl and $D$ the ordinary gradient. Since $\mathbf Q(R_i;B)D_B=0$ in operator products, the first nonzero coefficient in (4) satisfies
$$
                      Y_i D=0,\qquad D^*Y_i=0 .
$$
The lower coefficients are zero, so no product corrections enter these identities. Also $Y_i(p)=O(|p|^2)$. The zero at $p=0$ follows by testing against the gradient at first order in momentum. Full inversion $x\mapsto -x$ preserves the constant 12 flux, and the known tree-gauge action is invariant as a value under inversion. Under link reversal the tangent frame includes a background parallel transport. At the leading nonzero flux coefficient this change uses only the **zero-flux** transformation, because all lower coefficients vanish. Thus in midpoint frames inversion gives evenness of $Y_i$ exactly as for a zero-field invariant Hessian. This supplies the second order. The same reasoning applies to the two charged copies after complexification.

### 3.1 A mixed Schur identity

For input $A_i$ and output flux $B$ write $T_i(B)$ for the derivative of the minimizing interpolation in the single-step tree slice, expressed in the original background frames, so $T_i(0)=T_i$. The coefficients through order two have uniform exponential bounds, by the flat pivot gap and the inverse differentiation of §3 of the gauge comparison. The two Hessians at incoming depths $i+1$ and $i$ differ in the fine block alone, since the stationary fields and the derivative of the pin at constant flux are the same. For the output difference one has the exact operator identity
$$
 \mathbf Q(A_{i+2}-A_{i+1};B)
      = T_{i+1}(B)^*\ \mathbf Q(A_{i+1}-A_i;B/4)\ T_i(B).            \tag{5}
$$
Indeed pair the joint Hessian difference between the two interpolation graphs $(T_{i+1}(B),I)$ on the left and $(T_i(B),I)$ on the right. In the first joint form its left graph annihilates all free fine variations, so its pairing is the first Schur complement. In the second form the right graph does the same. Subtract. This argument uses the same background and fixed tangent tree slice on both sides and is valid prior to the split into charges.

Substitute (4) into (5) and take $[B^2]$. The contribution of $R_i$ has no product derivatives, internal frame derivatives, or derivatives of either interpolator, since its first two coefficients vanish. With all links grouped into cells this gives
$$
       Y_{i+1}=\tfrac1{16}T_{i+1}^*Y_i T_i+F_i,\qquad
                               \|F_i\|_\rho\le C a_i                  \tag{6}
$$
at some positive $\rho$. The source is the order-two coefficient of the lifted $L_i$ term in (5) minus that of $L_{i+1}$ on the left. It has the stated bound by (4), the one-step bounds, and the finite-order product formula, including conversion of fine frames to cell frames. The shifts in the cell cost at most a polynomial factor times absolute kernels, absorbed in the exponential. No estimate for $Y_i$ is used for this bound. The factor $1/16$ comes from the **angle** $B/4$ in the Hessian. The fine volume is included separately in the matrix product. This is different from assigning an additional $1/16$ per depth to a scalar density of $B^2$.

The kernel $F_i$ annihilates gradients on both sides and vanishes to order at least two in momentum. For the mixed term in (6) gradient annihilation follows from the gradient lifts and the inversion argument applies modulo gradients. Alternatively, factor $Y_i$ through two curls as just below. At flat momentum zero both interpolators on fine curls vanish, so that term is quadratic in output momentum. This suffices for $F_i$. The equality of actions at one step ensures that the resulting kernel is translation invariant on the coarse lattice.

### 3.2 Uniform propagation of the mixed term

Any exponentially local $Y$ with the two gradient identities and order at least two in momentum can be written $Y=d^* K d$ with an exponential norm bound on $K$ at a smaller exponent, linear in the original bound. In [the two-slot division proof](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders) start with order two in place of four. The degree-zero right slot $B$ in that proof then has vanishing order at least one, which suffices to invert its contraction. The output kernel need only be bounded. This works for complex coefficients and without self-adjointness, omitting the final average if necessary.

For a source transported $h$ times in (6), the mixed product without the factor $16^{-h}$ is
$$
                     T_{k+1,h}^* Y T_{k,h}
$$
for some incoming depth $k$. Its exponential norm at a fixed smaller exponent is bounded by $C\|Y\|_\rho$, **independent of $h$**. Indeed put the curl on each interpolation, then use [the cell symbols of the cubic proof, (9)](WILSON_SYM27_CUBIC.md#24-local-estimates-inside-the-whole-cell) on a common strip. Both have cell $\ell^2$ norm bounded by a constant. For each relative displacement in $K$ the right cell offset is a permutation of the left one, and the shift between the two output cells is at most $4+|u|_1/2^h$ at fine displacement $u$. Cauchy–Schwarz in the cell, summation in $u$, and contour shifting give the bound exactly as in [the quadratic transport estimate](WILSON_SYM27_ONE_LOOP.md#5-the-quadratic-transport-loses-two-powers-of-length), here without the two extra differences. The same argument at $h=1$ gives the vanishing needed for $F_i$. Successive tree maps equal the long interpolation modulo gradients by stationary composition.

Unrolling (6) and estimating each source just once proves
$$
              \|Y_j\|_{\rho'}\le C16^{-j}
                  + C\sum_{i<j}16^{-(j-1-i)}(i+1)4^{-i}
                  \le C'(j+1)4^{-j}.                                 \tag{7}
$$
This procedure never tries to divide a general fourth-order link polynomial by four curls.

## 4. Passage to the finite part

Equations (4) and (7) now control the successive differences of the three Hessian coefficients, in exponential kernel norm, by $C a_j$. Their weighted Taylor terms through degree two vanish by the common leading symbol and spin term of [the gauge comparison, (13)](WILSON_SYM27_BETA.md#6-universal-singular-part-in-one-set-of-lattice-units). The twisted resolvent difference argument there therefore has bound $C a_j (|p|+m)^{-5}$ at order $B^2$ for $0<m\le1$, using a fixed smaller radius for momentum derivatives. Its integral is bounded by $C a_j/m$. The difference of the order-two log coefficients at mass one is $O(a_j)$ by the positive interpolation formula. Integrate the resolvent difference in $m^2$ down to zero. This gives $|c_{j+1}-c_j|\le C a_j$. Equation (2) of the gauge comparison proves (1). The argument only uses finite-order Taylor bounds from the classical construction.

## 5. An exact massive Wilson reference

For the sake of a separate benchmark keep the Wilson action at all masses, before any pinning. Write $w_0$ as in [the gauge comparison, (5)](WILSON_SYM27_BETA.md#4-comparing-two-gauges-with-matched-masses) and put
$$
       \Delta_{\rm W}(m)=2(w_0(m)-w_0(m/2)),\qquad
       A(s)=e^{-2s}I_0(2s),\qquad T(s)=I_1(2s)/I_0(2s).
$$
The reduction to one integral is
$$
 \boxed{\displaystyle
    \Delta_{\rm W}(m)=\int_0^\infty (e^{-m^2s/4}-e^{-m^2s})\,A(s)^4
        \left\{6-2T(s)+s\left(8+16T(s)+\tfrac{16}3 T(s)^2\right)\right\}ds .} \tag{8}
$$
For the constant-spin reference of [Route C, Wave 20](mass_gap_swarm_20261221/route_c_crossover/verify_wave20_af_limit_and_clamped_grid.py) the expression in braces is instead
$s(32-\tfrac83 T^2)$. Its magnetic check takes the scalar magnetic Laplacian eigenvalues and adds or subtracts $2\sin(2B)$. This gives the correct constant spin term at low momentum. The Wilson plaquette has additional dependence on the direction and momentum of the gauge variation.

### 5.1 The two components in the flux plane

Write $G=2\sum_i(1-\cos p_i)$, $X=e^{ip_1}$, $Y=e^{-ip_2}$ and let $c_i=\cos p_i$, $s_i=\sin p_i$ within this calculation only. In the charge $+2$ starting-vertex phased symbol the diagonal entries of $H_0$ in directions 1 and 2 and its upper off-diagonal entry are
$$
 \begin{aligned}
 H_{11}&=G+2(\cos B-1)-2\cos(p_2+B)+2c_2,\\
 H_{22}&=G+2(\cos B-1)-2\cos(p_1-B)+2c_1,\\
 H_{12}&=(e^{-iB}-1)(X+XY+Y)-(e^{iB}-1).
 \end{aligned}                                                       \tag{9}
$$
The lower entry is its conjugate on the real torus. The two directions outside the plane have scalar symbol $G$ and no cross terms. Their contribution cancels the ghost in each charge.

Here is one derivation of (9). Use charged tangent $z=x+iy$ for $\mathbf j x+\mathbf k y$. In the symmetric gauge take the plaquette based at the origin in the order $+1,+2,-1,-2$. The four left tangent insertions transported to the initial frame are
$$
      z_1(0),\quad z_2(e_1),\quad -e^{2iB}z_1(e_2),
                          \quad -e^{2iB}z_2(0).
$$
The last insertion on the reversed link uses the **end** frame of the path, so also carries the full plaquette phase. In these four variables the Wilson Hessian has diagonal $\cos B$ and entry $e^{-iB}$ above the diagonal. This follows by differentiating $1-\operatorname{Re}U_p$ and using that the scalar and $\mathbf i$ components of the product of two charged imaginary quaternions are $-\operatorname{Re}(\bar z w)$ and $\operatorname{Im}(\bar z w)$. For a pair of offsets $u,v$ divide by $e^{iB u\wedge v}$ when extracting the coefficient of displacement $v-u$. Add the gauge term $D_B D_B^*$, whose 12 entry is $e^{-iB}XY-X-Y+1$ by the displacement product. This gives (9). All zero-flux plaquette planes have commuting translations and the ordinary cancellation with the gauge term. In the neutral sector the 12-curl square is simply multiplied by $\cos B$, so its rank-one change has trace $(\cos B-1)(4-2c_1-2c_2)$.

### 5.2 Resolvent and integration

Let $\mu=m^2$, $R=(G+\mu)^{-1}$ and use the order-two product formula in [§3 of the gauge comparison](WILSON_SYM27_BETA.md#3-traces-with-magnetic-translations). For a scalar inverse at charge $q$ the first correction vanishes, and the second is
$$
         q^2\{2(c_1 s_2^2+c_2 s_1^2)R^4-c_1c_2 R^3\}.
$$
After periodic integration by parts this becomes $-(q^2/3)c_1c_2 R^3$ under the integral. In fact integrate $\partial_2(s_2 R^3)c_1$ and the exchanged expression. For $H=G I+B V+B^2 U+O(B^3)$ there is the same scalar correction on each component plus $V^2R^3-U R^2$. The first-order inverse coefficient is $-VR^2$. The two first product corrections on $(G+\mu,-VR^2)$ and $(V,R)$ cancel by the scalar chain rule.

Equation (9) gives $V_{11}=2s_2$, $V_{22}=-2s_1$, $V_{12}=-i(1+X)(1+Y)$, so
$$
   \tfrac12\operatorname{tr} V^2=2(s_1^2+s_2^2)+4(1+c_1)(1+c_2),
   \qquad\operatorname{tr} U=c_1+c_2-2 .
$$
In the integral $2s_i^2 R^3$ can be replaced by $c_i R^2/2$ using $\partial_i(s_i R^2)$. For each charged copy this combines with $-\tfrac12\operatorname{tr}U R^2$ to give $R^2$. Include both charged copies, the neutral contribution $\tfrac12(2-c_1-c_2)R^2$, and the scalar correction. By symmetry of the momentum measure,
$$
 \partial_\mu w_0(\sqrt\mu)=
  \int_{[-\pi,\pi]^4}
    \left\{(3-c_1)R^2+(8+16c_1+\tfrac{16}3 c_1c_2)R^3\right\}
                                             \frac{d^4p}{(2\pi)^4}.  \tag{10}
$$
Use the Laplace integrals for $R^2$ and $R^3$ with factors $s$ and $s^2/2$. The angular integrals of $e^{-sG},c_1 e^{-sG},c_1c_2 e^{-sG}$ give $A^4,A^4 T,A^4 T^2$. Integrating (10) from $m^2/4$ to $m^2$ and multiplying by two proves (8).

## 6. Scales and controls

As $s\to\infty$, $A(s)=(4\pi s)^{-1/2}(1+1/(16s)+O(s^{-2}))$ and $T(s)=1-1/(4s)+O(s^{-2})$. These first corrections follow, for example, directly by scaling the angular integral of $e^{-2s(1-\cos p)}$ by $u=\sqrt{s}p$. The exponential becomes $e^{-u^2}(1+u^4/(12s)+O(s^{-2}(1+|u|^8)))$ on $|u|\le s^{1/12}$, where the remainder is bounded after allowing an extra $|u|^6$ term. Outside that interval the Gaussian bound from $1-\cos p\ge 2p^2/\pi^2$ gives an exponentially small contribution in $s^{1/6}$. The extra cosine in the numerator of $T$ gives the term $-u^2/(2s)$ before the quotient. The integrated kernels multiplying the difference of exponentials have the expansions
$$
 \begin{array}{ll}
  \text{Wilson} & \dfrac{11}{6\pi^2 s}+\dfrac{7}{24\pi^2s^2}
                                             +O(s^{-3}),\\[5pt]
  \text{constant spin} & \dfrac{11}{6\pi^2 s}+\dfrac{13}{24\pi^2s^2}
                                             +O(s^{-3}).
 \end{array}                                                         \tag{11}
$$
Indeed for the Wilson kernel the coefficient inside braces is $(88/3)s-8/3+O(1/s)$, prior to including the $1/(4s)$ correction from $A^4$. The first term of either integrated expression gives $11\log 2/(3\pi^2)$ by integrating the exponential difference divided by $s$. Subtract that kernel on $(0,\infty)$. On $s\le1$ the difference of exponentials is at most $3m^2 s/4$, giving an $O(m^2)$ error there. On $1<s<m^{-2}$ use this same bound against $O(s^{-2})$, and above $m^{-2}$ use the bound one. Thus each reference has error $O(m^2(1+|\log m|))$. With $m_j=4\cdot2^{-j}$ this is $O((j+1)4^{-j})$. Summing the tail in (1) and in this estimate proves the scheme-constant assertion in §1, for any fixed common shift in the scale indexing. The proof does not compute that constant for the pinning map.

The [numeric replay](scripts/wilson_bf_ladder.py) uses logarithmic integration in $s$ for both reference models and the step indices of [Route D's script](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave19_beta_and_slice.py). The latter begins its groups with $j=1$, hence $m=2$. [Results](data/wilson_bf_ladder.json) are in double precision.

| $j$ | Constant spin | Wilson Hessian |
|---|---:|---:|
| $0$ | 0.213054200 | 0.346621052 |
| $1$ | 0.357343828 | 0.392573647 |
| $2$ | 0.344171462 | 0.334646490 |
| $1$ through $6$ | 1.789248764 | 1.800026109 |
| $7$ through $12$ | 1.545603986 | 1.545406012 |
| $13$ through $18$ | 1.545071080 | 1.545070981 |

For a separate finite-flux check the script builds the charged plaquette matrices in Landau gauge, including the nonconstant phases of the tangents. It uses $B=\pi/N$ with $N=64,128,256,512$ and diagonalizes the $2N$-dimensional charged matrix in one magnetic cell. The neutral block is evaluated by its exact finite-flux rank-one change. After extrapolating in $B^2$, the differences from (8) at $m=4,2,1$ were below $9\cdot10^{-11}$. This extrapolation is a consistency check. It gives no interval certificate, and in particular no rate constant for the actual blocking map.

The two calculations answer different questions. Equations (8)–(11) specify precisely what a massive Wilson benchmark measures. Equations (1)–(7) concern the consecutive stationary actions entering the tree pivots. Their common logarithm does not identify the mass prescription with a finite pin at any fixed step.
