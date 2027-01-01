# A collective force correction on a transverse Gaussian gauge field

28 December 2026 · Comparison theorem for review · [Wilson force formula](WILSON_PAIRED_FORCE_ROTATION.md) · [Green kernel bounds](WILSON_GREEN_KERNEL_BOUNDS.md) · [Checks](scripts/wilson_rotation_current_checks.py)

## 1. A model retaining the longitudinal constraint

Consider a four-dimensional periodic rectangle with all periods greater than $4R+8$, $R\ge 32$, and with ratio of longest to shortest period at most a fixed $D_0$. Write $K$ for the positive scalar lattice Laplacian acting separately on link orientations and three real color components. Use the centered Gaussian on link fields $u$ satisfying $D^*u=0$ and zero mean in each orientation, with density there proportional to $\exp(-\beta\|d u\|^2/2)$. Here $D$ is the vertex difference and $d$ the plaquette curl. Since $d^*d+DD^*=K$ this has covariance $\beta^{-1}P K^\dagger P$, with $P$ the orthogonal projection onto that subspace and the dagger removing constants. The two operators commute. In particular $J=d^*d\,u=Ku$ exactly.

Use the box of tails $\Lambda=\{|x|_\infty\le \lfloor R/3\rfloor\}$ and its Dirichlet Green kernel $G$ separately on each orientation, extended by zero. Set $M=R/8$, $\phi_y=(1-\log(1+|y|)/\log M)_+$, evaluated at the nearest lift, and for links $l=(y,z)$ let $\Phi_l=(\phi_y+\phi_z)/2$. Write
$$
 B=\tfrac12(\Phi G+G\Phi),\quad A a=[e,a],\quad
 V_l=(\phi_y-\phi_z)e+\Phi_l A u_l,\qquad Z=A B J                 \tag{1}
$$
for a unit color $e$. These are the terms through first order, in spatial quaternion coordinates, of the gauge velocity with parameters $\phi e$ and the [Wilson correction (11)](WILSON_PAIRED_FORCE_ROTATION.md#4-contact-with-the-linear-theory). All distances and link weights $w_l$ use the marked root as before. Let $N$ be the shortest period and $L_*=1+\log(N/R)/\log^2 R$. Let $F=\mathbb E|f|^2$, $G_f=\mathbb E\sum_l w_l|\partial_l f|^2$ for a smooth scalar or vector function on the ambient Euclidean space, evaluated on the transverse law. Then
$$
 \boxed{\displaystyle
  \mathbb E\, |f|^2\sum_l\frac{|V_l-Z_l|^2}{w_l}
      \le \frac{C F}{\log R}+\frac C\beta\left(F+L_*\frac{G_f}{\beta}\right).} \tag{2}
$$
The constants are uniform in the larger volume and $R$ at fixed $D_0$. Thus on $\log R\ge c\beta$ this meets the **scale** of the [nonlinear residual test](WILSON_PAIRED_FORCE_ROTATION.md#3-a-concrete-residual-test) if $G_f=O(\beta F)$ and $L_*=O(1)$, in particular along a diagonal with $\log N=O(\beta)$. The observable may depend on the whole field. Equation (2) is a statement about a Gaussian law. The truncated velocity $V$ is not asserted to generate a gauge symmetry of that law.

## 2. Paying for the boundary and the removed constant mode

Let $G_{\rm per}$ denote the scalar periodic inverse with the constants removed. For $x$ within distance $M+1$ of the root,
$$
              (G_{\rm per})_{xx}-G_{xx}\le C/R^2 .                 \tag{3}
$$
Here and below the Dirichlet inverse on link slots means the scalar inverse on their tails. For the infinite inverse $G_\infty$, the bound $0\le (G_\infty)_{xx}-G_{xx}\le C/R^2$ follows from (1) of [the kernel estimate](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks) and the maximum principle applied to the harmonic difference with exterior values from $G_\infty$.

For clarity, the periodic diagonal is the normalized sum of the multiplier $1/\sum_\nu |e^{ip_\nu}-1|^2$ over the rectangular frequency grid excluding zero. It exceeds the corresponding integral by at most $C/R^2$, at bounded aspect ratio. On dyadic pieces of radius $a\ge1/N$, the Fourier coefficients are bounded by $C a^2(1+a|m|)^{-6}$ by six integrations by parts. The quadrature error is their sum at nonzero multiples of the periods by Fourier orthogonality, at most $C a^2(aN)^{-6}$, summable to $C/N^2$. Use a smooth partition supported away from zero on each piece, leaving a central nonnegative remainder supported at radius $O(1/N)$. This remainder has $O_{D_0}(1)$ nonzero grid points, of size at most $C_{D_0}N^2$ with normalization at most $N^{-4}$, which suffices. This proves (3). Without the aspect bound a long single axis can contribute a large low-frequency variance and (3) would require modification.

For one scalar component and orientation at tail $x$, let $b$ be row $x$ of $B$, zero outside $\Lambda$, and put $v_x=\Phi_x\mathbf 1_x-K b$ as a column, suppressing the orientation. If the row vanishes together with $\Phi_x$, the test vanishes. Otherwise $x\in\Lambda$. For the periodic scalar covariance one has the **exact** identity, with $n$ the number of sites,
$$
 \begin{aligned}
    v_x^\top G_{\rm per} v_x
       &=\Phi_x^2((G_{\rm per})_{xx}-G_{xx})
          +\frac{2\Phi_x}n\sum_y b_y\\
       &\quad+\tfrac14\sum_{\{y,z\}\subset\Lambda:\ y\sim z}
                           G_{xy}G_{xz}(\Phi_y-\Phi_z)^2 .           \tag{4}
 \end{aligned}
$$
Indeed $G_{\rm per}K=I-\mathbf1\mathbf1^\top/n$ and $b^\top K b$ uses the Dirichlet form because $b$ is zero outside. Complete the square around $\Phi_x G_{x\cdot}$ in that form. The error is one quarter of [the commutator row energy](WILSON_GREEN_KERNEL_BOUNDS.md#2-energy-of-the-commutator), proving (4).

The first two terms together are at most $C/R^2$, using (3) on the support of $\Phi$ and $\sum_y |b_y|\le C R^2$ by the kernel bound. The sum of $1/w_l$ over the box is $O(R^2)$. The last term summed with inverse weights is bounded by [the logarithmic cutoff estimate](WILSON_GREEN_KERNEL_BOUNDS.md#3-the-logarithmic-cutoff), unchanged by averaging two neighboring translates of the profile. Hence $\sum_x w_x^{-1} v_x^\top G_{\rm per}v_x\le C$ per orientation. The actual transverse covariance is dominated in quadratic forms by the scalar covariance on all components. In particular, including the color bracket of norm two,
$$
       \mathbb E\|W^{-1/2} A(\Phi u-BKu)\|^2\le C/\beta .           \tag{5}
$$

## 3. The field-dependent weight

Write $u=\beta^{-1/2}P(K^\dagger)^{1/2}g$ with standard Gaussian $g$. Let $Tg=W^{-1/2}A(\Phi u-BKu)$, so $\|T\|_{\rm HS}^2\le C/\beta$. It is important to allow $f$ to use links far outside the ball, where the weights have stopped growing. Write $H=\beta^{-1/2}P(K^\dagger)^{1/2}$. We claim
$$
              \|T H^\top W^{-1/2}\|_{\rm op}\le C\sqrt{L_*}/\beta . \tag{6}
$$

First, the kernels of $K^\dagger$ and $K^\dagger P$ are bounded by $C/(1+\operatorname{dist}(x,y))^2$ at bounded aspect. For the second operator the Fourier symbol on nonzero frequencies is the scalar multiplier times $I-D(p)D(p)^*/|D(p)|^2$, where $D(p)$ is the column of forward differences. The same derivative estimates as in §2 hold on each frequency piece. Summing its Fourier coefficients over period translates of a nearest displacement gives a bound $C a^2((1+a\,\operatorname{dist})^{-6}+(aN)^{-6})$. Indeed finitely many neighboring translates cost the first term up to a constant, and shells of the other translates give the second by summability in dimension four. The central frequencies cost $O(N^{-2})$ as before. Sum over scales.

On input columns with tail distance at most $R$, one has $\|H^\top W^{-1/2}\mathbf1_{\rm near}\|_{\rm op}\le C/\sqrt\beta$. Square the operator and apply the [Schur estimate](WILSON_GREEN_KERNEL_BOUNDS.md#1-operator-cost-with-arbitrary-rotations-of-individual-blocks) to the restricted kernel of $K^\dagger P$. Distances between these tails agree with the lifted ones. Compose with the Hilbert–Schmidt estimate on $T$.

For the remaining columns use the identity
$$
       \beta T H^\top W^{-1/2}
                = W^{-1/2} A(\Phi K^\dagger P-B P)W^{-1/2}.
$$
For $B P$, factor out $W^{-1/2} B W^{-1/2}$ of bounded norm and use
$\|\mathbf1_\Lambda W^{1/2}P W^{-1/2}\mathbf1_{\rm far}\|_{\rm op}\le C$
by the support sizes of the weights and $\|P\|\le1$. For the other term, the squared Hilbert–Schmidt norm on these columns is at most
$$
       C \left(\sum_{x}\frac{\Phi_x^2}{w_x}\right)
                       \frac{1+\log(N/R)}{R^2}
           \le C\frac{1+\log(N/R)}{\log^2 R}.
$$
Indeed the supported tails have radius at most $M+1$ and the far kernel decays quadratically, so its square sums logarithmically. For the first factor sum on dyadic shells inward from $M$, using $\Phi\le C(j+1)/\log R$ at radius comparable to $2^{-j}M$. This proves (6).

Finally Gaussian integration by parts for $X=\mathbb E |Tg|^2|f(Hg)|^2$ gives
$$
         X\le \|T\|_{\rm HS}^2 F
               +2\sqrt X\,\|T H^\top W^{-1/2}\|_{\rm op}\sqrt{G_f}.
$$
Indeed differentiate one factor of $Tg$ and then the squared reading. Apply Young's inequality and use (5),(6). This gives $X\le C F/\beta+C L_* G_f/\beta^2$. The deterministic term in (1) costs $C F/\log R$ by [the scalar cutoff](WILSON_GREEN_KERNEL_BOUNDS.md#3-the-logarithmic-cutoff), proving (2). The integration can first use smooth compactly supported readings followed by truncation and Fatou for finite right side.

## 4. Scope

The estimate controls the full first-order residual including the boundary and the weight of the observable. Its proof uses both the linear equation $J=K u$ on transverse fields and Gaussian integration by parts with the field covariance. [Transporting the color axis](WILSON_ROOTED_FORCE_PAIRS.md#2-a-family-that-survives-and-has-the-same-differential) preserves this differential and avoids the fixed-frame obstruction. In the Wilson problem the exact integration by parts [already works for the signed force subtraction](WILSON_PAIRED_FORCE_ROTATION.md#1-an-exact-family-of-subtractions). The missing estimate is on what remains after that subtraction in the interacting law. Small errors per link are insufficient without control of their sum over the growing region.
