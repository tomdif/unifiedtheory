# The constant Maxwell source separates the two positive-floor costs

28 December 2026 · Analytic proof for review · [Scalar threshold](WILSON_BALL_FLOOR_GAIN.md) · [Maxwell setup](WILSON_MAXWELL_BALL_RESPONSE.md) · [Bare test](WILSON_BARE_BALL_RESPONSE.md)

## 1. A strict separation for every fixed floor

Let $D=(-1,1)^4$, $U$ the unit ball, $I=\pi^2/6$, $A=|\partial U|=12I$, $p=(1-|x|^2)_+$ and $C=p+\eta$ on $D$ with $\eta>0$. Use a unit constant one-form $e$ in one color and the cube curl $\xi$ with $\delta\xi=e$ from the [Gaussian calculation](WILSON_MAXWELL_BALL_RESPONSE.md#3-sharp-response-and-possible-saturation). Write
$$
        F_\eta=6\mathcal R_\eta(W(\xi)),\qquad
        P_\eta=\sup_v\Phi_C(v).
$$
Symmetry of the cube makes $F_\eta$ independent of the unit direction. Then
$$
 \boxed{\displaystyle F_\eta>P_\eta,\qquad
   \frac{F_\eta}{I/2}=1+\frac3{\sqrt6}\sqrt\eta+o(\sqrt\eta),
   \qquad \frac{P_\eta}{I/2}=1+\frac3{\sqrt8}\sqrt\eta+o(\sqrt\eta).}       \tag{1}
$$
The last formula is the [scalar calculation](WILSON_BALL_FLOOR_GAIN.md#2-the-sharp-first-variation). In particular the difference is already present without a variance charge.

On first chaos the primal formula and a dual lower bound are
$$
\begin{aligned}
 F_\eta&=\inf_u\left(6\|\xi-u\|^2+\int_D C|\delta u|^2\right),\\
 F_\eta&\ge J(b):=2\int_D e\cdot b-\tfrac16\int_D|db|^2-\int_D|b|^2/C .
\end{aligned}                                                       \tag{2}
$$
Indeed the other chaoses are orthogonal in both forms. Use cube curls $u$ of finite full energy and one-forms $b$ in the completion of compactly supported smooth one-forms for the $L^2$ plus curl norm. The difference between the two objectives is
$6\|\xi-u-db/6\|^2+\int C|\delta u-b/C|^2$
by integration by parts. No assertion of dual attainment is needed.

For symmetric $v\in H^1_0(D)$, $\int|d(v e)|^2=(3/4)\int|\nabla v|^2$ by reflections and permutations, so $J(v e)=\Phi_C(v)$. Suppose equality held for the [scalar optimizer](WILSON_PROFILE_DUALITY.md#3-optimizing-this-bound) $v_*$. It would hold for every coordinate direction $e_i$. Testing $v_* e_i$ against compactly supported vector variations in $J$ forces
$$
 e_i-\delta d(v_*e_i)/6-v_* e_i/C=0
$$
in distributions. In components $\delta d(v_* e_i)=-(\Delta v_*)e_i+\nabla\partial_i v_*$. Thus all mixed second derivatives vanish and all diagonal second derivatives coincide. Their common value has every distributional first derivative zero by using a different diagonal index. Hence $v_*$ is a quadratic with scalar Hessian plus affine terms. Its zero trace on the faces forces the entire polynomial to vanish, contradicting the scalar equation. This proves strictness. The same argument works with every strictly positive continuous symmetric $C$ on the cube.

## 2. Lower estimate with a tangential correction

Use $b_0=p e/2$ and $\ell=\sqrt{\eta/6}$ in this note. Write $n=x/|x|$, $e_T=e-(e\cdot n)n$. Then
$$
       \delta d b_0/6=(e/2)1_U-(e_T/6)\,\sigma_{\partial U}.
$$
Choose a fixed smooth cutoff $0\le\chi\le1$ supported compactly inside $D$. Add
$$
 g=\begin{cases}
      \ell\chi e,&r<1,\\
      \ell\chi e^{-(r-1)/\ell} e_T,&r>1 .
    \end{cases}
$$
The jump is purely normal so it contributes nothing to $dg$. In detail, the surface part is $n^\flat\wedge[g]$ and vanishes. Extension by zero and mollification approximate $g$ in the required curl norm. Integration over the two regions uses only the common tangential trace.

Now $J(b_0)=I/2+O(\eta)$ and the linear term of $J(b_0+g)-J(b_0)$ is at least $\ell\int_{\partial U}\chi |e_T|^2/3$, as the remaining bulk terms are nonnegative. The interior quadratic cost is $O_\chi(\ell^2\log(1/\eta))$. Outside, $r=1+\ell s$ gives
$$
  \int_{D\setminus U}\left(|dg|^2/6+|g|^2/\eta\right)
              =\frac{\ell}6\int_{\partial U}\chi^2|e_T|^2+o_\chi(\ell).
$$
Indeed the leading derivative is $-\chi e^{-s}n^\flat\wedge e_T$ and the other terms are bounded by $O_\chi(\ell)e^{-s}$. Each leading square contributes half the stated cost. First take $\eta\downarrow0$ and then let the cutoffs approach one off the tangencies. The gain over $I/2$ is at least $\ell\int |e_T|^2/6+o(\ell)=A\ell/8+o(\ell)$ in the lower-limit sense.

## 3. Upper estimate by smoothing the curl

Take
$$
 \rho(r)=
 \begin{cases}
    (1-r^2)/2+\ell,&r\le1,\\
    \ell e^{-(r-1)/\ell},&r\ge1,
 \end{cases}
 \qquad
 u=\xi-\tfrac16\Pi_{\mathcal E}d(\rho e),
$$
where $\Pi_{\mathcal E}$ projects onto the cube curl space. This projection preserves distributional codifferential inside $D$ by testing against compactly supported curls. Since $\rho$ and $\rho'$ match at the sphere, $\delta d(\rho e)$ has no surface term and lies in $L^2$ for each fixed floor. The cube mode identity in [the domain proof](WILSON_MAXWELL_BALL_RESPONSE.md#2-identifying-the-zero-floor-form) therefore places $u$ in the full form domain. Projection decreases the norm, so (2) gives
$$
 F_\eta\le\int_D\left(\tfrac16|d(\rho e)|^2+
                         C|e-\tfrac16\delta d(\rho e)|^2\right).
$$
Inside, the first term integrates to $I/4$ and the second to $I/4+O(\eta)$. Outside, with $s=(r-1)/\ell$,
$$
 d(\rho e)=-e^{-s}n^\flat\wedge e,\qquad
 \delta d(\rho e)=-\ell^{-1}e^{-s}e_T+O(e^{-s}).
$$
The remaining terms in the exterior square after extracting its leading term integrate to $O(\eta)$, using bounded volume and $\int e^{-s}\,dx=O(\ell)$ there. The two leading squares each contribute $\ell\int_{\partial U}|e_T|^2/12+o(\ell)$ by dominated convergence. Rays truncated at the faces have upper $s$ limit tending to infinity except at the eight tangencies. This proves the matching upper bound and (1).

## 4. What this implies for the original estimate

In the [bare Wilson range and under its prior estimates](WILSON_BARE_BALL_RESPONSE.md#3-a-witness-for-the-reverse-inequality), the constant source used there has all four components one, hence squared length four. Equation (5) there, even discarding the additional variance, requires $K\ge4F_\eta$. The variational sufficient test at the same floor asks for $K<4P_\eta$. Therefore **no strictly positive fixed floor on those bare boxes makes the new scalar test pass**. This inference uses the bare Wilson limit only at fixed $\eta$. The subsequent expansion takes $\eta$ to zero separately.

The relative separation of these two numbers with respect to $2I$ is $3(1/\sqrt6-1/\sqrt8)\sqrt\eta+o(\sqrt\eta)$. The vector correction in §2 pays no leading cost for a normal component outside the ball. That component was still charged in the scalar estimate. A possible improvement would require an estimate using structure of Wilson responses beyond the scalar endpoint weights. Neither the bare obstruction nor this Maxwell calculation decides the inequality on a fixed physical cube.
