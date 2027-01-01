# Sharpness of the directional rotation bound

[Wilson rotation estimate](WILSON_ROTATION_STABILITY.md) · [Accepted rotations](WILSON_CUT_ROTATIONS.md) · [Exact checks](scripts/wilson_rotation_lower.py) · [Record](data/wilson_rotation_lower.json)

The factor $b^{3/2}$ in a bound on the squared directional derivative by one-tick loss cannot generally be reduced to $b$ using just positivity, the full transfer norm and the one-direction log-kernel curvature bound. A single comparison model also attains the $b^{-1/2}$ ratio of accepted form to one-tick loss for angles $c/b$. At angles $\alpha\log b/b$ with $\alpha>1/8$ that ratio diverges in the example.

This is a **comparison model** with two atoms and a sphere. It has none of the spatial plaquette geometry or local gauge symmetry required of the Wilson action. It explains a limitation of the rotation estimates. It gives no lower or upper bound on the mass of a Wilson particle.

## 1. An exact positive transfer

Use the compact space $\{-4e_0,4e_0\}\cup S^3$ in $\mathbb R^4$, with reference probability $\nu$ assigning mass $1/4$ to each atom and $1/2$ to probability Haar $\sigma$ on the unit quaternions. Put
$$
 w(x)=
 \begin{cases}
 1 &\text{on the atoms},\\
 e^{b(1-x_0^2)}&\text{on the sphere},
 \end{cases}
 \qquad
 K(x,y)=w(x)w(y)e^{b x\cdot y}.
$$
The kernel is strictly positive and positive semidefinite by the tensor power expansion of $e^{b x\cdot y}$. It defines a compact self-adjoint operator on $L^2(\nu)$. Use the Haar-preserving flow $R_t x=\exp(t\mathbf i)x$ on the sphere and keep the atoms fixed. Let $X$ denote its generator. The speed is at most one, $Xx_0=-x_1$ on the sphere, and
$$
     \left|\frac{d^2}{dt^2}\log K(R_t x,y)\right|\le 6b .
$$
Indeed $|X^2(x_0^2)|=2|x_1^2-x_0^2|\le2$, and the other variable has length at most four. Normalizing by the top eigenvalue leaves this curvature bound unchanged.

Let $\lambda_+,\lambda_-$ be the largest eigenvalues in the even and odd subspaces under $x\mapsto-x$, respectively. Write $h,j$ for the corresponding real unit eigenvectors, positive at $4e_0$. The Perron eigenvector $h$ is strictly positive. The stationary law, Markov transfer and odd unit state are
$$
   d\pi=h^2d\nu,\qquad P g=K(hg)/(\lambda_+ h),\qquad f=j/h .
$$
In particular $Pf=(\lambda_-/\lambda_+)f$ and $\pi(f)=0$.

## 2. The small transfer loss

Write $B=e^{16b}/4$ and let $C$ be the restriction of $K$ to the sphere with measure $\sigma/2$. For $\epsilon\in\{+1,-1\}$ the unit atom vector in the parity sector has values $\sqrt 2$ at $4e_0$ and $\epsilon\sqrt2$ at $-4e_0$. The operator in this sector has blocks
$$
 \begin{pmatrix}
 B+\epsilon e^{-16b}/4 & v_\epsilon^*\\
 v_\epsilon & C
 \end{pmatrix},
 \qquad
 v_\epsilon(x)=\frac{k_+(x)+\epsilon k_-(x)}{2\sqrt2},\qquad
 k_\pm(x)=e^{b(1-x_0^2\pm4x_0)},
$$
where $C$ acts on the indicated parity. The bound $\|C\|_{2\to2},\|C\|_{\infty\to\infty}\le e^{3b}/2$ follows from its kernel. Also $\|v_\epsilon\|_\infty\le e^{4b}$.

For all sufficiently large $b$, the atom Rayleigh quotient exceeds $\|C\|$. Each sector then has exactly one eigenvalue above $\|C\|$ by the codimension-one variational bound. Its unnormalized eigenvector has unit atom part and sphere part
$$
 u_\epsilon=(\lambda_\epsilon-C)^{-1}v_\epsilon,\qquad
 \lambda_\epsilon=B+\epsilon e^{-16b}/4+
          \langle v_\epsilon,(\lambda_\epsilon-C)^{-1}v_\epsilon\rangle .
$$
First $\lambda_\epsilon\ge B-e^{-16b}/4$, so the last term is $O(e^{8b}/B)$ and $|\lambda_\epsilon-B|=O(e^{-8b})$. Thus replacing the resolvent by $I/B$ in the quadratic form costs at most $O(e^{8b}e^{3b}/B^2)=O(e^{-21b})$. The cross term is
$$
 \|v_+\|^2-\|v_-\|^2
   =\frac14 e^{2b} I_b,\qquad
 I_b=\int_{S^3}e^{-2b x_0^2}\,d\sigma
     \sim \sqrt{\frac{2}{\pi_{\rm math} b}}.
$$
Here $\pi_{\rm math}$ is the circle constant. The density of $t=x_0$ is $(2/\pi_{\rm math})\sqrt{1-t^2}$ on $[-1,1]$, giving the equivalent by rescaling and dominated convergence. We obtain
$$
 \lambda_+-\lambda_-
    =e^{-16b}/2+e^{-14b}I_b+O(e^{-21b}),
 \qquad
 D_f=2\langle f,(I-P)f\rangle_\pi
    \sim 8\sqrt{2/\pi_{\rm math}}\,b^{-1/2}e^{-30b}.             \tag{1}
$$
For instance $a=b^{-1/2}e^{-30b}$ as the length of a tick gives a strictly positive finite limiting energy $-a^{-1}\log(\lambda_-/\lambda_+)\to4\sqrt{2/\pi_{\rm math}}$. The odd state is the first excitation for all sufficiently large $b$.

## 3. A narrow change of sign

On the sphere use the norm $\|g\|_*=\|g\|_\infty+b^{-1}\|Xg\|_\infty$. The resolvent bound on $L^\infty$ gives $\|u_\epsilon\|_\infty=O(e^{-12b})$. Differentiating just the output variable gives $\|Cg\|_*\le C_0 e^{3b}\|g\|_\infty$ and $\|v_\epsilon\|_*\le C_0 e^{4b}$. In
$$
 u_\epsilon-B^{-1}v_\epsilon
    =(\lambda_\epsilon^{-1}-B^{-1})v_\epsilon+\lambda_\epsilon^{-1}Cu_\epsilon
$$
these estimates give an error $O(e^{-25b})$ in the star norm. Normalizing the whole eigenvector multiplies it by $1+O(e^{-24b})$. Consequently on the sphere
$$
 \begin{aligned}
  h &= H+O_*(e^{-25b}),\qquad
      H=2\sqrt2 e^{-15b-bt^2}\cosh(4bt),\\
  j &= H\tanh(4bt)+O_*(e^{-25b}),\\
  f &= \tanh(4bt)+O_*(e^{-10b}).                                \tag{2}
 \end{aligned}
$$
For the quotient use $H\ge\sqrt2 e^{-15b}$, from $4|t|-t^2\ge0$, and $|XH|\le6bH$. In particular $h/H=1+O(e^{-10b})$ uniformly.

The squared derivative is supported on the sphere. Replacing $f$ in its derivative by $\tanh(4bt)$ costs $O(b e^{-22b})$ in $L^2(\pi)$ norm of the derivative error, since $\|h\|_{L^2(\sigma/2)}=O(e^{-12b})$. Using (2) and the conditional mean of $x_1^2$ given $x_0=t$, equal to $(1-t^2)/3$, gives
$$
 \begin{aligned}
 \|X f\|_\pi^2
  &\sim 64 b^2 e^{-30b}
          \int_{S^3} e^{-2bt^2} x_1^2\operatorname{sech}^2(4bt)\,d\sigma\\
  &\sim \frac{64}{3\pi_{\rm math}}\, b e^{-30b}.
 \end{aligned}
$$
The second step uses $u=bt$ and $\int_{\mathbb R}\operatorname{sech}^2(4u)\,du=1/2$. Thus
$$
             \frac{\|X f\|_\pi^2}{b^{3/2} D_f}
                     \longrightarrow \frac8{3\sqrt{2\pi_{\rm math}}}>0 .       \tag{3}
$$

## 4. The accepted finite step

Use the same lazy accepted form as in the [physical-cut calculation](WILSON_CUT_ROTATIONS.md). For angle $d$ and $z=R_d x$ it is
$$
 \mathcal D_d(f)=\frac14\int \min(h(x)^2,h(z)^2)|f(x)-f(z)|^2\,d\nu(x).
$$
Fix $c>0$ and put $d=c/b$. Then
$$
 \boxed{\displaystyle
 \mathcal D_{c/b}(f)\sim A(c)b^{-1}e^{-30b},\qquad
 A(c)=\frac1{\pi_{\rm math}}\int_0^1
          \sinh^2(4cv)\big(1-\tanh(2cv)\big)\,dv>0 .}              \tag{4}
$$
In particular $\mathcal D_{c/b}(f)/D_f$ is of order $1/\sqrt b$ even for this single fixed direction. This example has a positive limiting gap at the clock of (1), yet the accepted form of this rotation is $o(a)$.

To prove (4) the atoms contribute zero. On the sphere we can replace $h$ by $H$ with relative error $O(e^{-10b})$. The error from replacing $f$ by $\tanh(4bt)$ has square root of form at most $O(e^{-22b})$ by (2) and the sphere mass bound. Conditional on $t$, write $x_1=\sqrt{1-t^2}\,v$ with $v$ uniform on $[-1,1]$. In the integral put $u=bt$ and $u'=b z_0=u\cos d-b\sqrt{1-(u/b)^2}\,v\sin d$. Thus $u'\to u-cv$, and $|u-u'|\le c$ since $|Xx_0|\le1$. After extracting $e^{-30b}/b$ the prefactor from $H^2$, laziness and $\nu$ is $8/(4\cdot 2)=1$. The remaining density in $du\,dv$ tends to $1/\pi_{\rm math}$. The product of the smaller squared hyperbolic cosine and the squared difference of the hyperbolic tangents is exactly
$$
          \frac{\sinh^2(4(u-u'))}
                    {\max(\cosh^2(4u),\cosh^2(4u'))}.
$$
This gives an integrable majorant $\sinh^2(4c)\operatorname{sech}^2(4u)$ even with the Gaussian weights, which are at most one. The limiting integral in $u$ of the reciprocal maximum, with $u'=u-cv$, is $(1-\tanh(2c|v|))/2$ by splitting at $u=cv/2$. Dominated convergence proves (4).

For larger angles take $d=c_b/b$ with $c_b=\alpha\log b$ and $\alpha>0$. On $1-1/c_b\le v\le1$, $|u-c_b/2|\le1$, one has $u'=-c_b/2+O(1)$ uniformly as $b\to\infty$. The two readings tend to opposite signs, and both squared Perron factors are bounded below by a positive constant times $e^{-30b+4c_b}$, since $u^2/b$ and $(u')^2/b$ tend to zero. This set has reference mass at least a constant times $1/(bc_b)$. Hence
$$
     \frac{\mathcal D_d(f)}{D_f}
               \ge C_1\frac{e^{4c_b}}{\sqrt b\,c_b}
               \longrightarrow\infty
                \qquad(\alpha>1/8).
$$
The lower bound concerns this model and this family of moves only. A stronger estimate using the full Wilson action would require additional input.

## 5. Verification

The [finite script](scripts/wilson_rotation_lower.py) checks the two parity blocks, the scalar exponents in the resolvent estimates and the accepted-step hyperbolic identity with exact arithmetic. It also evaluates the nonzero limits by a deterministic numerical check. Run the script with Python 3 to reproduce the [record](data/wilson_rotation_lower.json). The spectral and asymptotic results above use the analytic proof.
