# Maxwell response to a quadratic ball profile

28 December 2026 · Proof for review · [Weighted form calculation](WILSON_CLOSED_FORMS_BALL.md) · [Passage to bare Wilson boxes](WILSON_BARE_BALL_RESPONSE.md)

## 1. Two quadratic forms on the same space

Let $D=(-1,1)^4$ contain the unit ball $U$, and extend $p=(1-|x|^2)_+$ by zero. Put $I=\int p=\pi^2/6$ and $|D|=16$. Use three independent real colors. Let $\mathcal E=\overline{d C_c^\infty(D;\Lambda^1)}$ in $L^2$ of two-forms, with the colors understood. This is the [cube curl space](WILSON_MAXWELL_BLOCK_PROJECTION.md#1-a-space-of-curls) rescaled to side 2. Its orthonormal basis consists of $\xi_a=d\Phi_a/\sqrt{r_a}$ with $\delta\xi_a=\sqrt{r_a}\Phi_a$, where $\Phi_a$ are the transverse sine-cosine one-forms and $r_a=\pi^2 |q_a|^2/4$. Indeed compactly supported smooth potentials have convergent product expansions together with their curls. Conversely the mode potentials can be cut off at each face in the curl norm, since the tangential components vanish at the face and differentiating the cutoff in the normal direction against a normal component gives zero.

On the Gaussian space of an isonormal process $W$ over $\mathcal E$, use polynomial readings of finitely many $W(\xi_a)$. Define
$$
   \mathcal Q_w(f)=\frac16\,\mathbb E\int_D w(x)
             \left|\sum_a \sqrt{r_a}\,\Phi_a(x)\,\partial_a f\right|^2\,dx
                               \quad (w=1,p).
$$
Here $\partial_a$ is the ordinary derivative with respect to $W(\xi_a)$. The factor $1/6$ is from the single-link clock. The unweighted form has the Hermite diagonal $\sum_a r_a\alpha_a/6$ on occupation $\alpha$. Complete in the norm $\|f\|^2+\mathcal Q_1(f)$ under a square root to obtain the common domain $\mathcal D$. Since $0\le p\le1$, $\mathcal Q_p$ extends continuously to this domain. For $\eta>0$ define
$$
 \mathcal R_\eta(f)=
       \inf_{g\in\mathcal D}\{\|f-g\|^2+\mathcal Q_p(g)+\eta\mathcal Q_1(g)\}.
$$
This is a quadratic form of a positive contraction. It is the same response as in [the reference test](WILSON_BALL_RESPONSE_CRITERION.md#1-experiment-and-statement) for the limiting Gaussian generator. The notation $\mathcal R_0$ uses the same infimum at zero. Monotonicity and testing any fixed competitor give $\mathcal R_\eta\downarrow\mathcal R_0$ as $\eta\downarrow0$.

## 2. Identifying the zero-floor form

Use the orthonormal basis $v_j$ of the subspace $\mathcal E_U$ from [the closed form proof](WILSON_CLOSED_FORMS_BALL.md#3-the-active-two-forms-in-four-dimensions), completed arbitrarily on its orthogonal complement. Define $q_j=\lambda_j/6$ in $\mathcal E_U$ and zero on the complement. Thus the positive single-particle values are 1 on the constant-source block and at least $4/3$ on every other block. Equation (3) of that proof gives the one-particle form diagonal on finite cube sums, and polarization gives all its mixed entries.

We check the domain at the sphere. Each new basis vector $v$ can be approximated by finite cube sums in both $L^2$ and the diagonal one-particle form norm. Indeed its codifferential inside the ball is either a polynomial or identically zero in distributions. Extend $v$ by zero beyond $D$, dilate outward to $v(x/(1+t))$, and convolve with a smooth approximate identity of radius $t/3$. On the unit ball its codifferential is the same mollification of the dilated interior codifferential times $(1+t)^{-1}$. No boundary distribution can enter since $(1+t/3)/(1+t)<1$. Thus the two-forms converge in $L^2$ and their codifferentials on $U$ converge uniformly to the interior polynomial or zero.

Restrict the mollifications to $D$ and orthogonally project onto $\mathcal E$. This preserves the distributional codifferential on $D$ by testing against compactly supported curls. For each projected $z$ and each cube mode,
$$
         \sqrt{r_a}\langle z,\xi_a\rangle
                                   =\langle\delta z,\Phi_a\rangle .
$$
One may use the curl cutoff argument of §1 to test the distributional identity here. Since $\delta z\in L^2(D)$ is divergence free, it is orthogonal to gradients of Dirichlet sine products. The [component expansion](WILSON_CONDITIONAL_MAXWELL_MODES.md#1-orthogonal-modes-of-the-relative-laplacian) therefore gives convergence of the finite cube sums together with their codifferentials in $L^2(D)$. The coefficient identity for $v_j$ in the ball likewise holds for $z$ by approximating $p a_j$ in $H^1_0(U)$. This proves convergence in the required diagonal norm. In particular the zero-floor domain has not acquired a boundary condition by an unjustified change of basis.

On a homogeneous Gaussian chaos take the corresponding symmetric tensor power. The gradient form is the sum of the one-particle forms on its slots. This follows by differentiating normalized Hermites, which removes one occupation with coefficient the square root of that occupation. Equivalently use the generating exponential of the Gaussian process and polarize. The one-particle approximation just proved extends to a fixed finite product by telescoping the tensor factors and then symmetrizing. Conversely the formula on cube polynomials shows convergence in the diagonal norm for every sequence converging in the full form norm. By truncating the diagonal series it follows that the infimum defining $\mathcal R_0$ is precisely the diagonal infimum over this larger closure.

## 3. Sharp response and possible saturation

In the new Gaussian basis, index normalized Hermites by $\nu$ and write $x_\nu=\sum_j q_j\nu_j$. For $f\in\mathcal D$,
$$
 \begin{aligned}
     \mathcal Q_p(f)&=\sum_\nu x_\nu |f_\nu|^2,\qquad
     \mathcal R_0(f)=\sum_\nu \frac{x_\nu}{1+x_\nu}|f_\nu|^2,\\
     \frac12\mathcal Q_p(f)-\mathcal R_0(f)
          &\ge\frac1{14}\sum_{x_\nu>1} x_\nu |f_\nu|^2 .           \tag{1}
 \end{aligned}
$$
Indeed each nonzero $x_\nu$ is either 1 or at least $4/3$. The equality sector in $\mathcal R_0\le\mathcal Q_p/2$ consists precisely of readings of the zero modes plus linear combinations of the twelve constant-source normals with coefficients depending only on zero modes, subject to domain membership. The twelve choices are four directions times three colors. A quadratic product of two active modes already has rate at least 2. These zero modes describe the orthogonal complement of local curls in a Gaussian Hilbert space. They have no asserted identification with exact fine Wilson variables.

For sharpness let $e$ be a constant one-form in one color. There exists $v\in\mathcal E$ with $\delta v=e$ on $D$. Explicitly use coefficients $\langle e,\Phi_a\rangle/\sqrt{r_a}$, square summable since the cube rates have a positive minimum. The field $e$ is divergence free and its normal component need not vanish. By the [projection formula](WILSON_CLOSED_FORMS_BALL.md#3-the-active-two-forms-in-four-dimensions),
$$
       f=W(v),\qquad \mathcal Q_p(f)=I|e|^2/6,\qquad
                     \mathcal R_0(f)=I|e|^2/12.                   \tag{2}
$$
The same values are approached by finite cube sums obtained by replacing $e$ on each axis by bounded transverse sine polynomials tending to its value in $L^2$. This uses full form convergence.

## 4. Uniformity when the floor decreases

For every $\epsilon>0$ there exists $\eta_0>0$ such that for $0<\eta\le\eta_0$ and all $f\in\mathcal D$,
$$
   \mathcal R_\eta(f)+\eta\operatorname{Var} f
                   \le\mathcal R_0(f)+\epsilon\mathcal Q_1(f).     \tag{3}
$$
All forms ignore constants. On mean-zero functions the unit ball of $\mathcal Q_1$ is compact in $L^2$, since the positive Hermite rates have a positive minimum, finite multiplicity below each finite bound and grow to infinity. The responses are continuous in $L^2$ with a common bound by the squared norm. Their monotone pointwise convergence is uniform on this compact set, by a finite net and the contraction bound. The variance there is bounded as well. Rescale to get (3). All the inequalities extend without a change of constants to Hilbert-valued coefficients by summing components. This uniformity is needed for limits with arbitrary dependence on the exterior.
