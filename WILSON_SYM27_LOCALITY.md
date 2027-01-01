# Exponential locality at every depth of quadratic Wilson blocking

23 December 2026 · Research proof for review · [27-path symbol and exact tests](WILSON_SYM27_STIFFNESS.md) · [Finite penalties](WILSON_SYM27_SOFT.md) · [Gemini's induction problem](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE14_BALABAN_MAYER_INDUCTION_AND_SLAB_EXIT.md)

## 1. Result

Take the four-dimensional linearized sym27 map, starting with the Wilson quadratic action and using the **same** penalty $\alpha\in[4,\infty]$ at each step. Here $\infty$ imposes the exact constraint. Let $Q_j$ be the precision on links after $j$ steps, extended by zero on gradients and at zero momentum. Normalize by the common bare coefficient, and write $d$ for the ordinary lattice curl. Use starting vertices to index links and faces and write $\|H\|_\rho=\sum_x e^{\rho|x|_1}\|H(x)\|$ for a translation-invariant matrix kernel. All units are those of the current lattice.

There are absolute $C<\infty$ and $\rho>0$, uniform in $j,\alpha$, with
$$
 \begin{split}
 Q_j&=d^*(I+K_j)d,\qquad K_j(0\ {\rm momentum})=0,\quad
                           \partial_k K_j(0\ {\rm momentum})=0,\\
 \|Q_j\|_\rho+\|K_j\|_\rho&\le C,\\
 \|Q_{j+1}-Q_j\|_\rho+\|K_{j+1}-K_j\|_\rho&\le C\,4^{-j}.             \tag{1}
 \end{split}
$$
The kernels are real and self-adjoint. The face representation is a choice, with $K_0=0$. The estimates pass to periodic lattices by periodization. In particular the next quadratic action can be written using exponentially decaying couplings between curvatures, with a correction vanishing to second order in momentum.

The pinned fluctuation inverse, the interpolation from a coarse background, and the fine gauge inverse at each subsequent step have uniform exponential decay as well (§7). The proof requires neither an infrared cutoff in the estimates nor a finite momentum grid. The unpinned gauge-field covariance is massless. The locality here concerns the **precision** and the **pinned** fluctuation problem.

## 2. A bound on the whole array of aliases

Use the midpoint conventions of [the symbol calculation](WILSON_SYM27_STIFFNESS.md#2-the-symbol-and-covariance-recursion). Write $r=\sin(k/2)$ componentwise, $S=r^\top r$, and $R(k)a=r\wedge a$. For real momenta let $\Pi$ be the orthogonal projection onto $r^\perp$. At complex momenta transposes in the analytic formulas are bilinear, with $S=\sum_i r_i^2$. Use operator norm from the ordinary Hermitian metric for estimates. The Hermitian adjoint of real midpoint matrices on the real axes extends by the transpose.

For $N=2^j$ the fine aliases are $p_\ell=(k+2\pi\ell)/N$, with representatives $-N/2\le\ell_i<N/2$ when $j>0$ and $\ell=0$ when $j=0$. Denote by $B_{j,\ell}(k)$ the product of the $j$ unnormalized matrices $G$ of the symbol calculation, from this fine alias to $k$, with $B_{0,0}=I$. Explicitly take $k_0=k$, $k_{a+1}=k_a/2+\pi\epsilon_a$ so $k_j=p_\ell$ and multiply $G(k_0,k_1)\cdots G(k_{j-1},k_j)$. Use signed top bits for negative representatives. A change by one full period in an intermediate alias multiplies the corresponding midpoint coordinates by signs which cancel at the next multiplication. Equivalently use the symbol at $p_\ell,2p_\ell,\ldots,2^{j-1}p_\ell$ and put the final midpoint signs at $k$. The gradient identity at each step gives
$$
       B_{j,\ell}\sin(p_\ell/2)=r/N .
$$

The weighted contraction of [§3 of the constrained calculation](WILSON_SYM27_STIFFNESS.md#3-exact-reduction-to-integer-polynomials) has a useful consequence. Since $\mathcal B^j(SI)$ is the transverse compression of $S\,4^{-j}\sum_\ell B_{j,\ell}B_{j,\ell}^{\top}$, for all real $k$ we have
$$
 \sum_\ell\|B_{j,\ell}^{\top}v\|^2\le\|v\|^2\quad(v\perp r,\ S>0),\qquad
 \left\|\left[R B_{j,\ell}\right]_\ell\right\|\le2.                    \tag{2}
$$
Brackets mean the horizontal concatenation as a single operator. The second assertion includes $S=0$ by continuity. The use of transverse vectors at each intermediate stage is valid because each $G^\top$ preserves that restriction. This estimate avoids summing $16^j$ separate bounds.

Each entry of $G$ has frequency at most one in each component of its **input** momentum. This follows from its products of sines, cosines and the priority integral. Thus in $k$ each entry of the entire bracket has frequency at most $\frac12+\sum_{a=1}^j 2^{-a}\le3/2$ per coordinate. The frequencies are rational with a common denominator. Testing between unit vectors and applying the maximum modulus principle to a Laurent polynomial in $e^{ik_i/(2N)}$ gives
$$
             \left\|\left[R B_{j,\ell}\right]_\ell\right\|
                     \le 2e^{(3/2)|\operatorname{Im}k|_1} .           \tag{3}
$$
Indeed after shifting by the maximum degree in the appropriate direction one has an ordinary polynomial in the disk. Apply this one coordinate at a time and take the supremum over test vectors. The constant is independent of the number of columns. Using an estimate for the whole unprojected vector potential in (2) would require additional control of the longitudinal direction.

## 3. Isolating the only pole near the real torus

For real nonzero $k$ a symmetric representative of the quotient covariance is
$$
 C_j(k)=
   \sum_\ell \frac{B_{j,\ell} B_{j,\ell}^{\top}}{D_{j,\ell}}
   +\frac1\alpha\sum_{a=0}^{j-1}4^{-a}
               \sum_\ell B_{a,\ell}B_{a,\ell}^{\top},
 \qquad
 D_{j,\ell}=4N^2 S(p_\ell).                                           \tag{4}
$$
Only the compression $\Pi C_j\Pi$ is prescribed. This is [the Gaussian recursion](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold) iterated with the initial representative $I/(4S)$. Its use at an intermediate step does not change any later transverse compression. Write
$$
 B=B_{j,0},\quad W=B B^\top,\quad D=D_{j,0},\quad C_j=W/D+V_j .
$$
Then $H_j=R V_j R^\top$ is holomorphic and uniformly bounded for $|\operatorname{Re} k_i|\le \pi+\epsilon$, $|\operatorname{Im} k_i|\le\epsilon$ with some fixed small $\epsilon>0$. In fact, for $\ell\ne0$ at least one component of $\operatorname{Re} k+2\pi\ell$ has distance at least $\pi-\epsilon$ from $2\pi N\mathbb Z$. The inequalities
$$
 \operatorname{Re}\sin^2(x+iy)\ge\sin^2 x-\sinh^2 y,\qquad
 \left|\sin(\theta/2)\right|\ge\operatorname{dist}(\theta,2\pi\mathbb Z)/\pi
$$
for real arguments give $\operatorname{Re}D_{j,\ell}\ge c>0$. Thus the first sum, omitting zero and multiplied by the two curls, is bounded using (3) on both sides of a block diagonal matrix of reciprocal denominators. The second uses (3) and $\sum 4^{-a}<\infty$. Away from any fixed real neighborhood of the origin the same argument, in a narrower strip, bounds $R C_j R^\top$ itself. Near zero,
$$
      B=I+O(|k|^2),\qquad W=I+O(|k|^2),\qquad
      D=\sum_i k_i^2+O(|k|^4),\qquad r^\top W^{-1}r=D/4.             \tag{5}
$$
The first estimate follows from $G(k_{a},k_a/2)=I+O(4^{-a}|k|^2)$ along the low branch. The identity follows from $r= N B\sin(k/(2N))$. The constants are uniform.

## 4. Reconstructing the precision through zero

First we need a bounded analytic representative of $V_j$ near zero. The two curls of the representative are already bounded, but dividing by $S^2$ near its complex zero set is unsafe. In the local coordinates $r$ use an antisymmetric index pair for each face. For an analytic symmetric $V$ and $H=(r\wedge) V(r\wedge)^\top$ set
$$
 \widehat V_{bl}(r)=
   \int_0^1 t^2(1-t)
       \sum_{a,c=1}^4(\partial_a\partial_c H_{ab,cl})(tr)\,dt .        \tag{6}
$$
Then $(r\wedge)\widehat V(r\wedge)^\top=H$. This gives a uniformly bounded lift on a smaller fixed neighborhood by Cauchy's derivative estimates applied to $H_j$.

Here is a verification of (6). For the homogeneous degree $n$ part of $V$, subtract its orthogonal projection on matrices $r a^\top+a r^\top$ for degree $n-1$ vector polynomials $a$, taking that space to be zero for $n=0$. Use the sum over matrix entries of the monomial inner product with squared norms $\beta!$ at multi-index $\beta$. Multiplication by $r_i$ has adjoint $\partial_i$. Thus the new symmetric representative satisfies $\sum_a\partial_a V_{ab}=0$ and it has unchanged double curl. Write $U_{b,cl}=r_c V_{bl}-r_l V_{bc}$. Its divergence in $b$ is zero by symmetry and the divergence condition. Euler's identity gives
$$
 \sum_a\partial_a H_{ab,cl}=(n+4)U_{b,cl},\qquad
 \sum_c\partial_c U_{b,cl}=(n+3)V_{bl}.
$$
Integrating with $t^2(1-t)$ divides by $(n+4)(n+3)$. Applying this to convergent Taylor series proves the identity. For each finite $j$ an analytic $V_j$ exists by (4), so no sufficiency assertion for arbitrary arrays $H$ is needed.

Put $U=W+D\widehat V_j$. It is uniformly invertible in a fixed ball at zero since $U=I+O(|k|^2)$. On real nonzero momenta the inverse of the transverse compression of $U/D$ extended by zero on gradients is
$$
 Q_j=D U^{-1}-
 \frac{4U^{-1} r r^\top U^{-1}}
      {1-4 r^\top W^{-1}\widehat V_j U^{-1}r}.                       \tag{7}
$$
Indeed the ordinary constrained inverse subtracts
$D U^{-1}rr^\top U^{-1}/(r^\top U^{-1}r)$ and the denominator factors by (5) and the resolvent identity. The new denominator tends uniformly to one. Formula (7) is therefore analytic, including on the complex characteristic cone. In particular $Q_j=4(S I-rr^\top)+O(|k|^4)$ with a uniform analytic bound.

Away from zero use $R^\top R=S\Pi$, so
$$
 \Pi C_j\Pi=S^{-2} R^\top(R C_j R^\top)R,\qquad
 Q_j=(\Pi C_j\Pi+I-\Pi)^{-1}-(I-\Pi).
$$
On the real compact set away from zero the inverse exists uniformly by $A_j\succeq I/65537$. Cauchy's estimates and §3 give a common complex neighborhood for this inverse. The formulas agree where they overlap by analytic continuation from real points. Returning to starting vertices restores periodicity and gives a single bounded holomorphic strip independent of depth and of the penalty. The same change of coordinates preserves $Q_j-Q_0=O(|k|^4)$.

## 5. The rate in an exponential norm

In (4) put $C_0=I/(4S)$ and $E=C_1-C_0$. For nonzero real momenta the representative of the difference is
$$
 C_{j+1}-C_j=4^{-j}\sum_\ell B_{j,\ell} E(p_\ell) B_{j,\ell}^\top .       \tag{8}
$$
The terms coming from the last $j$ noise insertions cancel. Intermediate representatives are immaterial after compression. One may equally use both curls on (8).

We detail the complex domain for this comparison. Away from zero on the real torus, $E$ is bounded in a sufficiently small strip. Near zero it is bounded whenever $|S(p)|\ge c_0 |p|^2$ for a fixed $c_0>0$ on that region. Indeed $G=I+O(|p|^2)$ on the low branch, $16S(p/2)-4S(p)=O(|p|^4)$, and all other terms are regular. For $k$ outside a fixed real neighborhood of zero and sufficiently small imaginary parts, these conditions hold uniformly at all $p_\ell$ reduced modulo $2\pi$. To see this, for an alias close to zero the distance of its real part from zero is at least $c/N$ and the imaginary part is at most $\epsilon'/N$. Take $\epsilon'$ sufficiently small relative to $c$. The estimate of §3 applies to the other aliases. By (3), (8) after both curls is $O(4^{-j})$ there. Since $S(k)$ is bounded away from zero, the same holds for the transverse compression. Use
$$
 Q_{j+1}-Q_j=-Q_j\Pi(C_{j+1}-C_j)\Pi Q_{j+1} .                         \tag{9}
$$

Near zero take a fixed small circle $|k_1|=r_*$ in the first complex variable and allow $|k_i|\le r_*/10$ for $i=2,3,4$. Take $r_*$ small enough for (7). Then $|\sum k_i^2|\ge0.97 r_*^2$, so $S(k)$ is bounded away from zero on this contour and $|S(k/N)|\ge c_0|k/N|^2$ uniformly. For the remaining aliases the earlier distance argument applies. Thus the right side of (9) has norm at most $C4^{-j}$ on the contour. Equation (9) holds there by the meromorphic identity obtained from the real equation, or directly by clearing all denominators at each finite depth. Its **left side** is holomorphic inside by (7). The maximum modulus principle gives the bound on the full smaller polydisk. Together the two regions contain a common strip after reducing its width. Shifting Fourier contours and taking a smaller exponential weight gives the $Q$ bounds of (1). This step retains the $4^{-j}$ factor even after passing to the exponential norm.

## 6. A local face representation with two vanishing orders

We give an explicit construction to preserve locality on the whole torus. In starting-vertex variables put $z_i=e^{ik_i}$, $b_i=z_i-1$, $Z=\operatorname{diag}(z_i)$, so the gradient is $b$ and $d=b\wedge$. Let $q$ be $Q_j-Q_0$ or an increment. It is bounded and analytic on a fixed product of annuli, obeys $q b=0$, $(Z^{-1}b)^\top q=0$, and vanishes to order four at $z=\mathbf1$. The matrix $L=Z^{-1}q$ is thus killed by contraction with $b$ on either index.

On alternating tensors let $\delta$ be contraction with $b$. Define $T_i f=(f(z)-f(z|_{z_i=1}))/b_i$ with the removable value, and let $\epsilon_i$ evaluate coefficients at $z_i=1$ while killing terms whose index set contains $i$. On this one copy of the exterior algebra set
$$
 h=\sum_{i=1}^4 e_i\wedge T_i\prod_{a<i}\epsilon_a .
$$
Then $\delta h+h\delta=I-\prod_i\epsilon_i$. In the single-coordinate relation the anticommutator is $I-\epsilon_i$, and different coordinates anticommute for the wedge and contraction terms. The preceding projections telescope the sum. The map loses at most one order of vanishing and is bounded from the sup norm on an annulus to that on a slightly smaller one, by ordinary holomorphic division near $1$ and the bounded quotient elsewhere. Use subscripts $L,R$ for two independent index spaces, with contractions on different spaces commuting.

Construct
$$
  A=h_L L,\quad B=h_L\delta_R A,\quad
  A'=A-\delta_L h_R B,\qquad J=h_R A'.
$$
In detail $\delta_L A=L$ and $\delta_L\delta_R A=0$, giving $\delta_L B=\delta_R A$. The right degree of $B$ is zero, but $B$ vanishes to order at least three, so $\delta_R h_R B=B$. Consequently $\delta_R A'=0$ and $\delta_L A'=L$. This proves $\delta_L\delta_R J=L$ with $J$ of degree $(2,2)$ and vanishing to order at least two. For link columns $a,c$,
$$
 a^\top q c=(b\wedge Za)^\top J (b\wedge c)
        = (d(z^{-1})a)^\top[-(\wedge^2 Z)J]\,(d(z)c).
$$
Here $b(z^{-1})=-Z^{-1}b$. Average the bracket with its transpose at $z^{-1}$ to obtain a self-adjoint representation. All operations preserve real Fourier coefficients. This is a fixed linear bounded construction on a smaller product of annuli, so applying it to $Q_j-Q_0$ gives $K_j$ as in (1), including the estimate for increments. One may also average over lattice symmetries, with the usual changes of orientation and base vertex. No positivity claim is made for the face extension outside the range of the curl.

## 7. Uniform pinned locality

In a cell of $2^4$ sites at coarse momentum $k$, use $P$ for the map on 64 fine links to four coarse links, and $D_f$ for the gradient of the 15 fine-site fields vanishing at the coarse site. Let $\mathfrak Q_j$ denote the fine precision in cell coordinates. For any fixed finite $\alpha\ge4$ define
$$
 H_j=\mathfrak Q_j+D_f D_f^*+\alpha P^*P,\qquad
 T_j=H_j^{-1}\alpha P^* .
$$
The pin here is on the **next** step. There is a uniform lower bound $H_j\succeq cI$ for real $k$. Indeed by (2) of [the finite penalty result](WILSON_SYM27_SOFT.md#1-recursion-and-sharp-penalty-threshold) one may replace $\mathfrak Q_j$ below by $(25/107)\mathfrak Q_0$. A curl-free field at nonzero coarse momentum is a gradient by the fine alias decomposition. If its block vanishes then the coarse gradient of the values on the coarse sites is zero, hence the field is a fine-site gradient in the range of $D_f$. Orthogonality to that range forces zero. At $k=0$ a curl-free field is a gradient plus a constant. The block sends constants to twice the constant and gradients to zero. The remaining gradient can be written with potential zero at the coarse site, so the same conclusion follows. Compactness gives the positive bound, already at $\alpha=4$.

The ghost matrix $D_f^*D_f$ is uniformly positive by the same compactness and the zero condition at the coarse site. The map $P$ is surjective. At nonzero momentum use the transverse lower bound for the constrained first step and the lifting of gradients, and at zero use constants. Thus for the constrained next step the saddle matrix
$$
       \begin{pmatrix}\mathfrak Q_j+D_fD_f^*&P^*\\ P&0\end{pmatrix}
$$
is invertible with uniform norm of the inverse. Indeed the possible blocks have compact closure at real $k$ by their upper and lower comparisons, and the homogeneous system first forces a vector in $\ker P$ of zero quadratic cost, then a zero multiplier. The same proof allows a lower-right block $-\alpha^{-1}I$ uniformly for $4\le\alpha\le\infty$. Its inverse contains the constrained or finite-penalty fluctuation inverse in the upper left and the interpolation in the upper right.

The kernels of all input matrices in these last two systems obey uniform exponential estimates in cell coordinates by (1) and finite range. An adjoint here extends analytically using the transposed matrix at the opposite momentum. The uniform real inverse bounds extend to a strip by the resolvent identity and Cauchy's estimates. Fourier contour shifting now proves the asserted exponential bounds for the fluctuation, gauge and interpolation kernels. The same inverse identity gives $O(4^{-j})$ convergence in an exponential norm for fixed choice of the next pin, since only the upper-left input changes. These conclusions apply on a torus by summing the infinite-lattice kernels over translates. They do not require extrapolation from small periodic samples.

**Remaining step.** The proof controls the stationary quadratic sequence. The nonlinear effective action contains terms beyond that sequence. One must control their evolution, the fluctuation integrals and the large-field contribution before a comparison with a strong-coupling reference at fixed physical scale follows.
