# A uniform bound on the cubic Taylor term under actual stationary blocking

23 December 2026 · Research proof for review · [Quadratic locality](WILSON_SYM27_LOCALITY.md) · [Positive references](WILSON_SYM27_POSITIVE.md) · [Gemini Route D, Wave 18](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE18_CLOSING_UV_REENTRY_1_AND_2.md)

## 1. Statement

Consider sym27 with one fixed penalty $4\le\alpha<\infty$, in units of the leading coefficient. Use the classical stationary action, obtained by minimizing over the intermediate fields in the positive stack with initial Wilson action. Only its Taylor coefficients at identity are needed. Write $\mathcal T_j$ for the classical action after $j$ steps and $S_j^+$ for the [positive reference](WILSON_SYM27_POSITIVE.md). Both have Hessian $Q_j$ at identity. In starting-vertex link coordinates $V_e=\exp A_e$ let
$$
       D_j(A)=[t^3]\big(\mathcal T_j(e^{tA})-S_j^+(e^{tA})\big).
$$
Use the infinite lattice for translation-invariant kernels and periodize afterwards. Equivalently test the polynomials on finitely supported fields, then use their coefficients on periodic fields. There are constants $C<\infty$, $\nu>0$ independent of $j$ such that each $D_j$ can be written
$$
 D_j(A)=\sum_{x\in\mathbb Z^4}\sum_{u,v\in\mathbb Z^4}
            K_j(u,v)[(dA)_x,(dA)_{x+u},(dA)_{x+v}],\qquad
         \sum_{u,v} e^{\nu(|u|_1+|v|_1)}\|K_j(u,v)\|\le C .            \tag{1}
$$
Here $d$ is the ordinary linear curl, with all six positive orientations at a site, and $K_j(u,v)$ a real trilinear form including the colors. This use of $K$ denotes a trilinear coefficient, separate from the quadratic kernels of the earlier notes.

More precisely, for $L=2^a$ write $T_{j,a}$ for the **linear minimizing interpolation** from level $j+a$ to level $j$ in the quadratic stack with starting precision $Q_j$. It is defined up to fine gradients. For a cubic $D$ of type (1) let $\|D\|_\nu$ be the infimum of the displayed coefficient norm over its representations. Then
$$
      \boxed{\displaystyle
       \|D\circ T_{j,a}\|_\nu\le C L^{-2}\|D\|_\nu .}                  \tag{2}
$$
The result is uniform in the initial depth, total number of further steps and periods, for the kernels obtained by periodization. Intermediate decompositions with small loss at each step are avoided by estimating the whole interpolation at once. In particular the factor $C$ is paid once for a source transported any number of steps.

The proof uses two ingredients. First, the minimizing **curvature** has a local $\ell^2$ bound and a local $\ell^4$ bound with gain $L^{-1}$, both with exponential spatial weights in output units. Second, a translation-invariant trilinear form in dimension four annihilating gradients in each argument has an exponentially local three-curl representation. We give the division argument explicitly since the Fourier variables in the three slots satisfy a product constraint.

Equation (2) concerns the classical cubic part. The constant is not asserted to be one. A scaling computation on a family of smooth continuum backgrounds does not imply a bound in this norm. Uniform control of the whole nonlinear action, the determinant and the fluctuations remains necessary for a renormalization proof.

## 2. Interpolation of curvatures

We prove a more precise linear statement. For $\xi\in B_L=\{0,\ldots,L-1\}^4$, there are real matrix coefficients $P_\xi(z)$ with
$$
     (d T_{j,a} A)_{Lx+\xi}
              =\sum_{z\in\mathbb Z^4}P_\xi(z)(dA)_{x+z}.
$$
Set $p_\xi=\sum_z e^{\lambda |z|_1}\|P_\xi(z)\|$ for a fixed $\lambda>0$. In counting norms on the cell,
$$
        \boxed{\displaystyle
           \|p\|_{\ell^2(B_L)}\le C,\qquad
           \|p\|_{\ell^4(B_L)}\le C/L .}                              \tag{3}
$$
The matrices are one choice of extension to all coarse face fields. The interpolation itself only needs exact curls. For $a=0$ take the identity.

### 2.1 Symbols

Use the [midpoint conventions and alias bounds](WILSON_SYM27_LOCALITY.md#2-a-bound-on-the-whole-array-of-aliases). Write $R(k)v=\sin(k/2)\wedge v$, $S(k)=\sum_\mu\sin^2(k_\mu/2)$, $p_\ell=(k+2\pi\ell)/L$ with centered representatives $-L/2\le\ell_i<L/2$. In this section $B_\ell=B_{a,\ell}$ is the product of the unnormalized matrices $G$ with midpoint signs as in that calculation, so the amplitude before Fourier normalization is $L B_\ell$ and
$$
      B_\ell\sin(p_\ell/2)=\sin(k/2)/L,\qquad
                \|[R(k)B_\ell]_\ell\|\le C .                          \tag{4}
$$
The bracket denotes horizontal concatenation. The last bound holds in a fixed complex strip about the real cube, uniformly in $L$, by (3) of that proof. Put $Q=Q_{j+a}(k)$. By the face representation there, on the same strip after shrinking,
$$
          Q=R(k)^\top E(k) R(k),\qquad \|E(k)\|\le C .
$$
The changes between midpoint and starting-vertex phases are included in $E$. Transposes in these analytic formulas are bilinear. In particular $\|[B_\ell^\top Q]_\ell^{\rm col}\|\le C$, where the last array is a vertical stack. Taking Hilbert–Schmidt norms instead costs a fixed factor because one side has bounded dimension.

Let $C_j(p)$ be the covariance representative of [the locality proof, (4)](WILSON_SYM27_LOCALITY.md#3-isolating-the-only-pole-near-the-real-torus). On the real axis away from zero its transverse compression is the inverse of $Q_j$. For a coarse link plane wave of amplitude $v$ and real $k\ne0$ the minimizing field at level $j$ has curvature amplitudes
$$
          F_\ell(k)v=
              2\mathrm i L^{-3} R(p_\ell) C_j(p_\ell) B_\ell^\top Q v.   \tag{5}
$$
For the normalization, in the unitary Fourier transform the map from each fine alias to the coarse amplitude is $L^{-1}B_\ell$, the link scaling $L$ divided by the square root $L^2$ of the volume ratio. Coarse conditioning in a linear Gaussian system gives the fine map $L^{-1} C_j B_\ell^\top Q$ on the quotient. This also follows by setting the first derivatives in the joint minimization to zero, with the independent penalty noises as additional variables. Returning to plane-wave values divides the fine amplitude by $L^2$. The final curl multiplies by $2\mathrm i R(p_\ell)$. At intermediate levels the transpose transports transverse vectors into transverse vectors, so no representative on gradient directions affects the result. Coarse gradients have fine gradient lifts with zero penalty.

### 2.2 The high aliases

For $\ell\ne0$ put $t_\ell=(1+|\ell|_1)/L$. On a fixed sufficiently small product of strips, $|\operatorname{Re}k_i|\le\pi+\epsilon$, $|\operatorname{Im}k_i|\le\epsilon$, one has
$$
 \begin{split}
 |S(p_\ell)|&\ge c t_\ell^2,\qquad
 \|R(p_\ell)\|+\max_\mu |e^{\mathrm i p_{\ell,\mu}}-1|\le C t_\ell,\\
 \|\Pi(p_\ell) C_j(p_\ell)\Pi(p_\ell)\|&\le C t_\ell^{-2},
 \quad \Pi(p)=R(p)^\top R(p)/S(p).                                  \tag{6}
 \end{split}
$$
Indeed the representatives give real distances to $2\pi\mathbb Z^4$ comparable to $t_\ell$ and imaginary parts at most $C\epsilon/L$. Use $\operatorname{Re}\sin^2(u+\mathrm i v)\ge\sin^2 u-\sinh^2 v$. For the inverse bound, $Q_j$ in midpoint coordinates is the ordinary $4(SI-rr^\top)$ plus a uniformly bounded analytic error of order $|p|^4$ near zero, $r=\sin(p/2)$. This follows from the two vanishing orders in the face representation. On this cone $\Pi$ is bounded. On its range divide by $4S$ and use a Neumann series near zero. Away from zero use the uniform real lower bound on the transverse precision and analytic continuation on a fixed tube, for instance by inverting $Q_j+4rr^\top$ there and compressing. This constructs the analytic compressed covariance in (6) without requiring a nonsingular unprojected representative. The identities are valid in this continuation by their real values. The same estimates with $t_0=1/L$ apply to $\ell=0$ outside a fixed small neighborhood of $k=0$ in the real cube, on a sufficiently narrow strip.

By (4), $B_\ell^\top Q$ is transverse to $\sin(p_\ell/2)$ and $R(p_\ell)\Pi(p_\ell)=R(p_\ell)$. Thus (5) uses only the compressed covariance. In the estimates below $\nabla$ on a fine plane wave multiplies by the four differences $e^{\mathrm i p_{\ell,\mu}}-1$. From (4)–(6) we obtain
$$
 \left(\sum_{\ell\ne0}\|F_\ell\|^2\right)^{1/2}\le C L^{-2},\qquad
 \left(\sum_{\ell\ne0}\|\nabla F_\ell\|^2\right)^{1/2}\le C L^{-3}.
                                                                         \tag{7}
$$
These are bounds on analytic functions on the whole indicated tube. The first uses $\max_{\ell\ne0} t_\ell^{-1}\le L$, the second cancels both powers of $t_\ell^{-1}$. No extra multiplicity $L^4$ occurs.

### 2.3 Cancellation on the low branch

Near $k=0$, $B=B_0=I+O(|k|^2)$ uniformly by the low-branch product. On the real punctured neighborhood a representative of the total covariance is
$$
      C_{\rm out}=L^{-2} B C_j(k/L) B^\top+V,\qquad
 V=L^{-2}\sum_{\ell\ne0}B_\ell C_j(p_\ell)B_\ell^\top
   +\frac1\alpha\sum_{h=0}^{a-1}4^{-h}
                \sum_\ell B_{h,\ell}B_{h,\ell}^\top .
$$
Only the compression matters, and $R(k)C_{\rm out}Q=R(k)$. The combination $R(k)VQ$ admits a uniformly bounded analytic continuation to a fixed ball at zero by (4), (6) and the bounded stacked matrices on both sides of the high-alias diagonal. The factor $L^{-2}$ covers the largest inverse bound. For the noise term sum $4^{-h}$.

The gradient identity gives $R(k/L)B^{-1}=L^{-1}(\wedge^2 B^{-1})R(k)$. Consequently
$$
     \boxed{\displaystyle
     F_0=2\mathrm i L^{-2}(\wedge^2 B^{-1})
                               \{ R(k)-R(k)VQ\}.}                      \tag{8}
$$
This agrees with (5) on the punctured real neighborhood, where it follows by multiplying the total covariance identity. Formula (8) supplies a holomorphic extension **across the whole small ball**, including complex null directions. In particular $\|F_0\|\le C L^{-2}$, $\|\nabla F_0\|\le C L^{-3}$ and $F_0(0)=0$. The other branches vanish at zero since $Q(0)=0$. Constant coarse modes lift to constant fine modes with zero curl. Together with the estimates off the small neighborhood this proves (7) with all aliases.
### 2.4 Local estimates inside the whole cell

Let $W_\xi(k)$ be the symbol mapping a coarse link amplitude in starting-vertex conventions to the fine face amplitude at $Lx+\xi$, with the common factor $e^{\mathrm i k\cdot x}$ suppressed. It is obtained by summing (5) over aliases with the plane-wave factors $e^{\mathrm i p_\ell\cdot\xi}$ and the appropriate midpoint phases. The latter are bounded analytic diagonal changes for fine faces and coarse links. For the internal first differences $\partial_{\rm int}$ on the cell only, (7) gives
$$
    \|W(k)\|_{\ell^2(B_L)}
          + L\|\partial_{\rm int} W(k)\|_{\ell^2(B_L)}\le C .           \tag{9}
$$
Indeed $e^{\mathrm i p_\ell\cdot\xi}=e^{\mathrm i k\cdot\xi/L}e^{2\pi\mathrm i\ell\cdot\xi/L}$ and the first factor is uniformly bounded in the strip. Cell Parseval costs $L^2$ in the norm. For the internal differences take the same sum after multiplying each alias by $e^{\mathrm i p_{\ell,\mu}}-1$. Internal differences suffice for the open-cube Sobolev estimate. The starting-vertex symbol is periodic. On the real cube this follows from the definition of the translation-covariant interpolation by coarse cells, equivalently by permuting aliases with the midpoint signs. The extensions therefore agree on overlapping neighborhoods of opposite faces by analyticity.

Now $W(k)b(k)=0$ for $b_i(k)=e^{\mathrm i k_i}-1$. Use [the exterior homotopy](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders) in the coarse link index. Since the degree is one, contraction by $b$ annihilates each row and the evaluation on degree zero is absent. Therefore $W(k)=P(k)d(k)$ with $d(k)=b\wedge$ in starting-vertex coordinates. The division is bounded from one product of annuli to a smaller one also for the vector-valued norm in (9). Each internal difference commutes with evaluation and division in the momentum variables. Fourier contour shifting on a smaller strip gives
$$
     \|P_\cdot(z)\|_2+ L\|\partial_{\rm int}P_\cdot(z)\|_2
                                                     \le C e^{-c|z|_1}.
$$
The coefficients can be taken real since the division respects real Laurent coefficients. Apply the [four-dimensional cube Sobolev estimate](WILSON_CUBE_COULOMB.md#2-estimates-for-linear-fields) componentwise, subtracting the mean and bounding its $\ell^4$ norm by $L^{-1}$ times the $\ell^2$ norm. This gives $\|P_\cdot(z)\|_4\le C L^{-1} e^{-c|z|_1}$. Sum in $z$ by the triangle inequality with a smaller exponential weight to obtain (3).

## 3. Transport of a trilinear action

Let the old coefficient be $K(u,v)$ as in (1). Fix $u,v$, write a fine base as $Lx+\xi$ and decompose $\xi+u=Lq_u+\xi_u$, $\xi+v=Lq_v+\xi_v$ in the fundamental cell. Insert the three representations of §2 with coarse shifts $z_1,z_2,z_3$. The new relative offsets are $q_u+z_2-z_1$, $q_v+z_3-z_1$. Their summed lengths are at most
$$
    8+(|u|_1+|v|_1)/L+2|z_1|_1+|z_2|_1+|z_3|_1 .
$$
Choose $2\nu\le\lambda$. After the weighted sums in the $z_i$, the remaining factor for this pair of offsets is bounded by
$$
       \sum_{\xi\in B_L} p_\xi p_{\xi_u}p_{\xi_v}
             \le\|p\|_2\|p\|_4^2\le C L^{-2}.                          \tag{10}
$$
Both offset maps are permutations of the cell. The change of base from $x$ to $x+z_1$ has no multiplicity. This proves (2) on taking the infimum. It also proves the estimate on periodic lattices, using the lifted representation with sums over the cover. The bound is for arbitrary input polarizations and all coarse momenta. In particular a large component at a cell interface is included in the same sum.

## 4. A three-curl division lemma in four dimensions

Let $D$ be a translation-invariant trilinear form in link fields, with exponentially summable coefficients in the two relative offsets. Assume $D$ annihilates an ordinary gradient in any slot. Then $D$ has a representation by a trilinear coefficient on curls, with an exponentially summable bound at a smaller exponent depending only on the original exponent. Its new norm is bounded linearly by the original norm. All constructions apply separately to each color choice.

Write the analytic symbol in two independent Laurent variables $z,w$ with four coordinates each. The slot frequencies can be taken as $z,w,t=(zw)^{-1}$, with products componentwise. Use alternating covariant indices for each slot, and let $\delta_1,\delta_2,\delta_3$ be contractions with $z-1,w-1,t-1$ respectively. These act in separate exterior spaces and commute across slots. The array $D$ has degrees $(1,1,1)$ and $\delta_i D=0$. We seek an analytic $K$ of degrees $(2,2,2)$ with $\delta_1\delta_2\delta_3 K=D$. This is precisely the required representation by the three maps $b\wedge$.

For one independent variable use the bounded homotopy $h$ in [the locality proof, §6](WILSON_SYM27_LOCALITY.md#6-a-local-face-representation-with-two-vanishing-orders). Thus $\delta h+h\delta=1$ in positive degree. In degree zero the right side is identity minus evaluation at one. All operators below can use successively narrower product annuli. A fixed change of independent coordinates among $(z,w,t)$ costs a fixed shrinkage. The number of operations does not depend on the lattice.

Use first the independence of $z,w$. Put
$$
       U=h_1 h_2 D,\qquad A=\delta_3 U .
$$
Then $\delta_1\delta_2 U=D$, $A$ has degrees $(2,2,0)$, $\delta_1\delta_2 A=0$ and $A$ vanishes at $t=1$. Split
$$
       A=\delta_1 B+\delta_2 C,\qquad B=h_1 A,\quad C=h_1h_2\delta_1 A .
$$
Indeed $\delta_2\delta_1 A=0$ and $h_1$ commutes with $\delta_2$. The difficulty is that $B,C$ need not separately vanish at $t=1$.

Restrict to $w=z^{-1}$ and denote restrictions by primes. On this submanifold $\delta_1 B'+\delta_2 C'=0$ with $B',C'$ of degrees $(3,2),(2,3)$ in the remaining slots. Both single-slot complexes are still exact in positive degree, since $z$ and $w=z^{-1}$ are individually valid coordinates. We **do not** commute the two homotopies with the other slot's contraction on this submanifold. There exist arrays $E,F,G$ of degrees $(4,2),(2,4),(3,3)$ there with
$$
               B'=\delta_1 E+\delta_2 G,\qquad
               C'=\delta_2 F-\delta_1 G .                             \tag{11}
$$
To see it, $\delta_1\delta_2 B'=0$, so $\delta_2 B'=\delta_1 H$ with $H$ of degree $(4,1)$. Then $\delta_1\delta_2 H=0$. Since $\delta_2 H$ has **top left degree four**, it must be zero by exactness and absence of degree five. Now $H=\delta_2 E$. Therefore $\delta_2(B'-\delta_1 E)=0$, giving $G$, and then $\delta_2(C'+\delta_1 G)=0$ gives $F$. All primitives use the single-variable homotopy in the corresponding slot.

Extend $E,F,G$ off the submanifold as functions of $z$ alone. Subtract the right sides of (11), using the full contractions, from $B,C$ to obtain $B_0,C_0$. This preserves $\delta_1 B+\delta_2 C$ since the mixed terms cancel, and now both restrictions are zero. In variables $(z,t)$ take $B_1=h_3 B_0$, $C_1=h_3 C_0$. The degree-zero evaluation vanishes, so $\delta_3 B_1=B_0$, $\delta_3 C_1=C_0$. Thus
$$
       U_0=U-\delta_1 B_1-\delta_2 C_1,\qquad
       \delta_3 U_0=0,\qquad\delta_1\delta_2 U_0=D .
$$
Taking $K=h_3 U_0$ finishes the division. Restriction, extension and homotopy have bounded analytic norms on the chosen smaller domains. Fourier inversion gives the weighted coefficient bound. This proof explains why using three independent momentum divisions in succession without a correction at $zw=1$ would be insufficient.
## 5. The actual classical Taylor sequence

Define the one-step source
$$
     B_j(A)=[t^3]\{\operatorname{stat}_{U}
         (S_j^+(U)+\tfrac\alpha2\sum_e|B_e(U)-(\exp t A)_e|^2)
                                        -S_{j+1}^+(\exp t A)\}.
$$
The stationary value uses the analytic branch at identity in the tree gauge. For any fixed number of steps this agrees near identity with the minimization of the full stack by [the global comparison](WILSON_SYM27_POSITIVE.md#3-rough-fine-fields-around-a-prescribed-regular-output). The symbol $B_e$ here denotes the polar block. For the exact constraint the pin expression would require a separate interpretation, so we use finite penalties.

The link coefficient of $B_j$ has a uniform exponential norm at some positive exponent. Indeed, for a stationary analytic action whose first derivative at the origin vanishes, the output cubic coefficient is the joint cubic evaluated on the **linear** stationary interpolation and the coarse direction. Terms involving the second derivative of the minimizing field in the quadratic action vanish by the linear stationary equations. The input action's cubic coefficients have uniform exponential norms by [the two-path expansion](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms). Pin coefficients have fixed finite support with bounded norm at the flat field. The one-step tree interpolation has uniform exponential decay by the positive lower bound on the tree Hessian and exponential inversion. Substitution into a trilinear kernel preserves these bounds at a smaller exponent. Explicitly each relative distance is bounded by the original relative distance in cell units plus the lengths of the two substitution legs, with bounded within-cell shifts. Each leg appears at most twice, and only finitely many intra-cell offsets occur. All of these statements hold on the cover, with periodization giving the coefficients on each finite torus.

There are no terms of degree zero, one or two in the difference defining $B_j$, by positivity at identity and the quadratic Schur recursion for $Q_{j+1}$. Gauge invariance of both actions now implies that its cubic form annihilates gradients in each slot. Indeed the transformation with parameter $t h$ of $\exp(t A)$ has log $t(A+D h)+O(t^2)$, so the homogeneous coefficient is unchanged by $A\mapsto A+D h$. Polarization gives the assertion for the trilinear form. The identities on the cover follow also from those at every period by density of the momentum grids. Apply §4 to obtain
$$
                        \sup_j\|B_j\|_\nu<\infty                        \tag{12}
$$
for sufficiently small $\nu>0$. All choices of exponent are made once, at these one-step sources and (3).

For the true classical stack, stationary substitution and sequential Schur elimination at identity give the **exact polynomial recursion**
$$
       D_0=0,\qquad D_{j+1}=B_j+D_j\circ T_{j,1}.
$$
The incoming difference starts in degree three. It cannot change the linear interpolation, and its only contribution at that order is its own cubic on the linear minimizing field. Gauge choices have no effect because the form annihilates gradients. Compositions of the linear interpolations agree on the quotient with $T_{j,a}$ by unique quadratic minimization there. Thus
$$
      D_n=\sum_{j=0}^{n-1}B_j\circ T_{j+1,n-1-j}.
$$
Apply (2) to each summand and sum $\sum_{a\ge0}4^{-a}=4/3$. This proves (1). In particular contributions born at least $h$ dyadic steps earlier have norm at most $C4^{-h}$ in total. This conclusion does not require the bound for a **single** dyadic step to be smaller than one.

## 6. A limit and a global smooth extension of the cubic

The sources $B_j$ converge in the trilinear norm at rate $O(4^{-j})$ after decreasing $\nu$ once. Indeed the successive differences of the input actions in their path norm and of their one-step flat interpolation kernels are $O(4^{-j})$ by [the positive extension](WILSON_SYM27_POSITIVE.md) and [the inverse identity](WILSON_SYM27_LOCALITY.md#7-uniform-pinned-locality). The link-coefficient estimates of §5 apply to the telescoped difference, and §4 is a bounded linear construction. The same argument shows that for each fixed $a$ the contributions $B_j\circ T_{j+1,a}$ are Cauchy in the representation norm. To keep the exponent independent of $a$ in this last assertion, use the factorization of §2.4. At fixed $a$ the cell symbol is Cauchy on a smaller strip of **fixed** width by the following argument. On the real torus the finite composition of the one-step link interpolations converges uniformly as $j\to\infty$, and the cell curvature symbols are uniformly bounded on the tube of (9). At fixed finite cell size the normal family theorem and uniqueness on the real torus then give uniform convergence on a smaller tube. Apply the same homotopy and Fourier estimates there. Hence the tails from §5 and convergence of each fixed-age term give a limit $D_\infty$ in a common exponential representation norm. One can use the complete quotient of exponentially weighted coefficient arrays by the closed subspace representing the zero polynomial. Closedness follows by testing on finitely supported fields. No rate of approach of $D_n$ to $D_\infty$ is needed for (1).

There is a simple global representative of the cubic with small first and second derivatives. Fix smooth $\psi=1$ on $[0,1]$ and zero on $[4,\infty)$, and $0<r\le1$. Replace the linear curls in (1) by
$$
       F_{x,\mu\nu}^{(r)}=
       \psi(|V_{x,\mu\nu}-1|^2/r^2)\operatorname{Im} V_{x,\mu\nu}.
$$
Transport the second and third face colors to $x$ along fixed shortest paths on the cover and periodize afterwards. Average the coefficient over simultaneous constant color conjugation first, preserving the represented polynomial and the norm bound, to ensure gauge invariance. This defines a global smooth correction $R_j^{(r)}$. It has the prescribed cubic term at identity and no lower ones. For $0\le k\le4$, the absolute sums of the derivatives of the terms anchored at a site, over all $k$ link arguments, with a small exponential weight on their distance to that site, are bounded by
$$
                       C_k r^{3-k} .                                  \tag{13}
$$
A derivative of order $q$ on one clipped face costs $C_q r^{1-q}$ by the chain rule and the support of the cutoff. Derivatives on transports contribute at most powers of path length, absorbed by the spare exponential weight. The undifferentiated total correction is bounded by $C M r^3$ in a box of $M$ sites. For a specified link derivative summed over anchors the same argument applies by translation. This is a local clipping of individual faces and gives no extensive factor in a single-link bound.

The correction is analytic near the identity and has fixed range for each **cutoff dependency**, even when its transport paths are long. In the shift construction of [the integral proof, §3](WILSON_SYM27_INTEGRAL.md#3-analytic-variations-without-differentiating-a-singular-polar-map), include every adjacent face in the short regular neighborhood of each moving link. At a sufficiently regular center choose the displacement cutoff a small fixed multiple of $r$. Whenever a link moves, every clipped face containing it stays on the constant-one branch. Any other clipped face is independent of the shift if none of its links moves. Thus the dependence on the independent center shifts is analytic for fixed real integration variables, with no need to analytically continue $\psi$ across its transition shell. Path transports themselves are entire in these link charts. For fixed small $r$, (13) supplies small lower derivatives, bounded higher ones, and the polynomial count of pairs of paths in the [path expansion](WILSON_SYM27_PATH_INTEGRAL.md). This yields an admissible perturbation for a further fixed step near a regular center. Its fourth-derivative constant can depend on $r$.

The construction matches the **cubic Taylor coefficient**. It makes no assertion that this correction agrees with the full classical discrepancy away from identity, or that the remaining higher terms have a common bound through a number of steps growing with $b$.
## 7. Numerical convention checks

The [replay](scripts/wilson_sym27_cubic.py) builds a second interpolation from Gemini's [independent 79-path implementation](mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave12_parametrix_rg.py) in starting-vertex cell coordinates. It forms the incoming precision on each cell by assembling the previous Schur complements on its 16 aliases, solves the gauge-fixed 64-dimensional system, then composes the maps on the desired levels and takes ordinary curls. It compares against (5) with the noise terms included on every level. Across 24 comparisons at $\alpha=4,18$ and $(j,a)=(0,1),(0,2),(1,1)$, maximum entry discrepancies were below $9\,10^{-16}$ on the curvature and $2.5\,10^{-14}$ on the precision. It also compares the low-branch identity (8) near the origin. The [record](data/wilson_sym27_cubic.json) contains 24 additional plane-wave cell profiles through $L=16$. These test normalizations and sample fields. They do not evaluate the weighted kernel norm in (3) by sampling.

The [classical continuation](WILSON_SYM27_CLASSICAL.md) uses (3) to treat the higher terms by an absolutely summable series with local face insertions.
