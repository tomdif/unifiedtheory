# The proposed small-rotation lower bound cannot detect a bounded physical band

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier rotation test](WILSON_CUT_ROTATIONS.md) · [Posterior identity](external/yang_mills/ActualPosteriorMetricLowBand.txt) · [Scalar Lean checks](UnifiedTheory/Audit/WilsonRotationStability.lean) · [Replay](scripts/wilson_rotation_stability.py) · [Record](data/wilson_rotation_stability.json)

For the original stationary $SU(2)$ Wilson transfer, every unit vector in a fixed bounded physical energy band satisfies
$$
 \boxed{\displaystyle
  \sup_{d\le c/b}\langle f,(I-M)f\rangle_\pi=O_{c,E_*}(a/\sqrt b).}       \tag{1}
$$
Here $a$ is the tick, $b$ multiplies $1-\operatorname{Tr}(U_p)/2$, $\log(1/a)/b\to\gamma\in(0,\infty)$, and $M$ is the lazy Metropolis motion of [the rotation test](WILSON_CUT_ROTATIONS.md). The supremum is over the specified motions with total squared angle at most $d^2$, for any fixed $c$. The constants are independent of the number of links and the state. A motion may be chosen separately for each state.

Consequently the proposed lower bound $\kappa a$ in [that test, §4](WILSON_CUT_ROTATIONS.md#4-band-exclusion-and-the-missing-lower-bound) fails along **any** subsequence on which the centered band is nonempty. This includes a band containing a massive excitation of bounded energy. To prove that lower bound in a chosen band one would already have to exclude the entire centered band eventually. This is a limitation of the test. It implies neither existence nor absence of a mass gap.

## 1. The finite-regulator theorem

Use the exact positive symmetric kernel $K$, positive unit eigenfunction $h$, stationary measure $\pi=h^2 dx$ and Markov operator $P=h^{-1}K h$ from [§1](WILSON_CUT_ROTATIONS.md#1-statement), on product Haar $dx$. The normalization gives $\|K\|=1$ on the full Haar space. Spatial periods are at least three. On physical functions $P$ is the original transfer with the Perron eigenvalue divided out.

Parametrize each motion by a Haar-preserving flow $R_t$ with sum of squared angular speeds at most one. Velocities may depend on retained links and must be constant in the specified left or right frames along the orbit. This includes the transported path rotations. We take $R_d$ as the proposal. Write $X$ for differentiation along the flow. Set
$$
 H=9b,\quad U_y(x)=X\log K(x,y),\quad L=X\log h .
$$
The curvature estimate $|X U_y|\le H$ follows from [the four velocities in a plaquette](WILSON_CUT_ROTATIONS.md#2-a-score-tail-weighted-by-the-physical-state). All derivatives and changes of variable below are along this one flow. At fixed finite regulator the smooth strictly positive kernel and compact links bound all necessary orbit derivatives, including with a measurable choice of the velocities. Transverse derivatives of those velocities are unnecessary.

For $\|g\|_\pi=1$ let $F=Pg$ and
$$
             \Delta=1-\|F\|_\pi^2=\langle g,(I-P^2)g\rangle_\pi .
$$
Then
$$
 \boxed{\displaystyle
       \|XF\|_\pi^2\le40 H\Delta \sqrt{1+\log(1/\Delta)} .}          \tag{2}
$$
At $\Delta=0$ this means zero, since the transition has full support. In particular $\Delta$ measures the tiny loss of the original input. The square root of its logarithm will be important.

## 2. A pair of independent neighbors

Let $P_x(dy)=K(x,y)h(y)dy/h(x)$ and let $y,z$ be conditionally independent given $x$ with this law. Write $C(x)=\operatorname{Var}_{P_x}(U_y)$, $V(x)=\operatorname{Var}_{P_x}(g)$ and $w(x)=h(x)^2 V(x)$. For complex functions use absolute squares. Differentiation gives
$$
 L=\mathbb E_x U_y,\quad XL=C+\mathbb E_x XU_y,\quad
 XF=\mathbb E_x[(U_y-L)(g(y)-F(x))].
$$
Therefore $XL\ge-H$ and $|XF|^2\le C V$. The problem with using the vacuum average of $C$ is that $V$ depends on $x$. Its **own** density has a useful representation,
$$
 w(x)=\frac12\int K(x,y)K(x,z)h(y)h(z)|g(y)-g(z)|^2\,dy\,dz ,
 \qquad \int w\,dx=\Delta .                                       \tag{3}
$$
Both denominators have canceled. For fixed $y,z$ let $J(x)=K(x,y)K(x,z)$ and $S=U_y+U_z=X\log J$. Since $|XS|\le2H$, integration of $X(JS)$ gives $\int J S^2\le2H\int J$. Integrating (3) and using Cauchy–Schwarz yields
$$
                       \int |Xw|\,dx\le\sqrt{2H}\,\Delta .          \tag{4}
$$
In particular the cost is relative to the full loss even if it is exponentially small.

For $B\ge4\sqrt H$ set $\mathcal E=\{|L|>2B\}$. Clip $L$ at $\pm2B$, obtaining $L_c$. Haar integration by parts gives
$$
 \begin{aligned}
 \int_{\mathcal E^c} h^2 |XF|^2 dx
 &\le\int_{\mathcal E^c} w C\,dx
 \le H\Delta+\int w X L_c\,dx\\
 &\le (H+2B\sqrt{2H})\Delta .                                    \tag{5}
 \end{aligned}
$$
One may use smooth increasing clips and pass to the limit. The derivative of $L$ is zero almost everywhere in either threshold level set along an orbit, by the one-dimensional statement and Haar invariance. A further argument is needed on $\mathcal E$.

## 3. High scores in a state of arbitrary amplitude

Put $T=\exp[-B^2/(16H)]$. For $j=0,1,2$ let $K_{s,j}$ have kernel $K(x,y) |U_y|^j\,1_{\{|U_y|>s\}}$. On $s\ge\sqrt{2H}$,
$$
             \|K_{s,j}\|\le2s^j e^{-s^2/(2H)} .                    \tag{6}
$$
Indeed for $\lambda=s/H$ the function $u^j e^{-\lambda u}$ decreases for $u\ge s$. The kernel $K(x,y)e^{\pm\lambda U_y}$ is bounded by $e^{H\lambda^2/2} K(R_{\pm\lambda}x,y)$ by the lower Taylor bound. The shifted kernels have norm one by Haar invariance. Pointwise domination by positive kernels proves (6), without requiring the truncation to be symmetric.

With $J,S$ as in §2 the same argument at curvature $2H$, now integrating $x$ for each fixed $y,z$, gives
$$
  \int J S^2\,1_{\{|S|>B/2\}}\,dx
        \le 2(B/2)^2 T\int J\,dx .                               \tag{7}
$$
It is the **sum** of two scores that admits this estimate relative to the mass at fixed endpoints.

Define
$$
 Q(x)=\mathbb E_x[U_y^2\,1_{\{|U_y|>B\}}],\qquad
 \Phi(x)=K(h|g|)(x)=h(x)\mathbb E_x|g| .
$$
We claim
$$
                 \int Q\Phi^2\,dx\le24 B^2 T .                    \tag{8}
$$
To see this, insert the expectation over $y$ in $Q$. For each such $y$, split $\mathbb E_x |g(z)|$ in $\Phi$ according to whether $|U_z|\le |U_y|/2$. Pay a factor two when squaring the two pieces.

For the smaller $z$ scores, Cauchy–Schwarz bounds the squared partial mean by the partial second moment. Use the elementary inequality
$$
                |g(z)|^2\le |g(z)-g(y)|^2+2|g(y)g(z)|.
$$
In the first term, $|S|\ge |U_y|/2>B/2$. The weight $h(x)^2P_x(dy)P_x(dz)$ is $J(x)h(y)h(z)\,dy\,dz$. Thus (7) and (3) give a bound $4\cdot 2(B/2)^2 T\cdot2\Delta=4B^2 T\Delta$. The second term is at most $2\langle K_{B,2}(h|g|),\Phi\rangle_{dx}\le4 B^2 T$ by (6).

For the larger $z$ scores use $|U_y|\le2|U_z|$ **inside** the partial mean. Since $|U_z|>B/2$, the cost before the factor two is at most $4\|K_{B/2,1}(h|g|)\|_2^2\le4B^2T$. This step permits $U_y$ and $U_z$ to be large with opposite signs. Combining the estimates proves (8).

On $\mathcal E$, $|L|\le B+\sqrt Q$ implies $L^2\le4Q$ and $Q\ge B^2$. Hence
$$
           \int_{\mathcal E}\Phi^2\,dx\le24T,\qquad
           \int_{\mathcal E} L^2\Phi^2\,dx\le96B^2T .              \tag{9}
$$
Since $h XF=XK(hg)-L K(hg)$, use $|XK(hg)|\le B\Phi+K_{B,1}(h|g|)$ and (6). The squared norm on $\mathcal E$ is at most
$$
                 (4\cdot24+4\cdot4+2\cdot96)B^2T=304B^2T .        \tag{10}
$$
Together with (5) this proves the finite bound
$$
            \|XF\|_\pi^2\le (H+2B\sqrt{2H})\Delta+304B^2T .        \tag{11}
$$
For $l=1+\log(1/\Delta)$ take $B^2=176 H l$. Then $T=e^{-11l}$, $l\,\Delta^{10}\le1$, $304\cdot176<e^{11}$ and $2\sqrt{352}<38$. Substitution proves (2).

## 4. Passing to accepted finite moves

Use the form (1) of the [physical cut rotations](WILSON_CUT_ROTATIONS.md#1-statement) for $z=R_d x$. With $M_d$ its lazy operator, define $J_d=\exp(2Bd+Hd^2)$. We claim
$$
 \boxed{\displaystyle
 \mathcal D_{M_d}(F)
       \le J_d\left(\frac{d^2}{4}\|XF\|_\pi^2+80T\right).}          \tag{12}
$$
One cannot simply replace the minimum of the endpoint densities by the density anywhere on the intervening path. The latter may dip below both endpoints.

When $x,z\notin\mathcal E$, the bound $XL\ge-H$ implies $|L(R_t x)|\le2B+Hd$ throughout $0\le t\le d$, by using the initial endpoint for the lower bound and the final one for the upper bound. Comparing with the nearer endpoint shows
$$
         \min(h(x)^2,h(z)^2)\le J_d h(R_t x)^2 .
$$
Write the difference of $F$ as the integral of its derivative. Cauchy–Schwarz along the path and Haar preservation give the first term of (12).

When $x\in\mathcal E$, (9) controls $\Phi(x)$ on this set. At the other endpoint use the lower Taylor bound **backward** from $z$ on $|U_y(z)|\le B$. This gives
$$
           \Phi(z)\le\sqrt{J_d}\,\Phi(x)+K_{B,0}(h|g|)(z) .
$$
Thus $\int_{x\in\mathcal E}\Phi(z)^2 dx\le(48J_d+8)T$ by (6) and the change of variable $x\mapsto z$. The integrand in the form, including $1/4$, is at most $(\Phi(x)^2+\Phi(z)^2)/2$. The same estimates in reverse apply on $z\in\mathcal E$. In total this costs at most $(32+48J_d)T$, proving (12).

For a physical unit vector $f$ of energy at most $E_*$, take $g=P^{-1}f/\|P^{-1}f\|_\pi$ on that band. Then $\Delta\le 1-e^{-2aE_*}\le2aE_*$ and one recovers $f$ from $F$ with a squared norm multiplier at most $e^{2aE_*}$. Choose $B=K_0 b$ with $K_0>12\sqrt\gamma$ fixed. Here $T=\exp(-K_0^2 b/144)$, exponentially smaller than $a$. At $d\le c/b$, $J_d$ stays bounded. Substitution in (11)–(12) proves (1).

There is a wider range and a useful dependence on the energy. For $0\le E_*\le E_{\rm max}$ with fixed finite $E_{\rm max}$, uniformly for $0\le d\le \sigma\log b/b$,
$$
 \mathcal D_{M_d}(f)\le C e^{2K_0bd+9bd^2}
            \left(d^2 b^{3/2}a E_* + (1+b^2d^2)e^{-K_0^2 b/144}\right). \tag{13}
$$
In particular the supremum remains $o(a)$ for every $\sigma<1/(48\sqrt\gamma)$, by choosing $K_0$ close enough to $12\sqrt\gamma$. This argument allows a growing number of moving links with no sparsity assumption.

## 5. Consequences for a lower bound

Suppose there really is a centered excitation at a bounded positive energy, massive or otherwise. Equation (1) says that it fails the proposed $c/b$ rotation test at scale $\kappa a$ for large $b$. Thus that sufficient test, taken literally on the whole band, is equivalent on this sequence to eventual emptiness of the centered band. It cannot be justified merely by the existence of a positive mass somewhere inside it.

At $d\le c/b$ the smaller target $\kappa a/\sqrt b$ would still give an energy bounded away from zero by (13), if available for some allowed motion of each centered low eigenstate. The [total gradient estimate](WILSON_TOTAL_GRADIENT.md) excludes even this lower bound for moves supported on $o(\sqrt N)$ specified links on a momentum eigenstate, with $N$ spatial sites. No such lower bound has been obtained for general motions. The [full spatial sweep test](WILSON_STAPLE_TRIG.md) concerns different operators and has a separate unproved lower bound. The physical-cut upper estimates constrain how a collective excitation can vary. They do not force one to vary.

A [two-well comparison](WILSON_ROTATION_LOWER.md) shows that the $b^{-1/2}$ loss relative to one-tick variation at angle $c/b$ can occur under the kernel and curvature assumptions of this proof. Its action is different from the Wilson action.

The finite checks verify the scalar constants, the two-neighbor cancellation, the derivative and the accepted form in explicitly computable models. The measure identities, differentiation, estimates and spectral inferences above are analytical.
