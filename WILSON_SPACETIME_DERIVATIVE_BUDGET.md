# Simultaneous derivatives of Wilson plaquette polynomials in four dimensions

27 December 2026 · Proof for review · [Local integer certificate](WILSON_FOUR_DIMENSIONAL_CHART.md) · [Spatial argument](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md)

## 1. Claim

Use the ordinary four-dimensional periodic $SU(2)$ Wilson law with all periods at least four, or stationary infinite time at finite spatial volume with these spatial periods. Take a finite set $\mathcal F$ of distinct elementary faces in arbitrary orientations, with no repeated unoriented face, and the set $B$ of all their links. Let $b\ge0$, $h=(1+b)^{-1/2}$ and
$$
  t_f=h^{-2}(1-\operatorname{Re}U_f),\qquad g=P(t),\qquad
  \mathcal V_B(g)=\mathbb E\operatorname{Var}(g\mid\text{all links outside }B).
$$
Here $P$ is any complex polynomial of total scalar degree at most $m\ge1$. Its coefficients are arbitrary deterministic numbers. With $s_j=2-j/(2m^2)$,
$$
 \boxed{\displaystyle
 \sum_{f_1,\ldots,f_j\in\mathcal F}
     \|(\partial_{f_1}\cdots\partial_{f_j}P)(t)\|_{s_j}^2
             \le [C(1+m)]^{C j}\mathcal V_B(g),\qquad 1\le j\le m .}  \tag{1}
$$
In particular this includes an arbitrarily thick time slab, every elementary face on a four-torus or just temporal faces in a single row. The conditioning hides only the actual links $B$. It does not require an enlarged hidden block. The proof uses changes on a larger region integrated over the original law.

For the downward-closed list of nonzero multi-indices of $P$, counted by $A$, one obtains
$$
   \operatorname{Var}g\le A[C(1+m)]^{Cm}\mathcal V_B(g),\qquad
   m!\sum_{|\alpha|=m}\alpha!|c_\alpha|^2
                               \le[C(1+m)]^{Cm}\mathcal V_B(g)          \tag{2}
$$
with $c_\alpha$ the ordinary monomial coefficients. These follow from (1) by the independent-sample Taylor argument in [spatial prediction §2](WILSON_PLAQUETTE_PREDICTION_COST.md#2-proof) and the order count in [the spatial derivative proof §3](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md#3-a-coefficient-consequence). The face moment estimates apply in all orientations. In particular all scalar plaquette traces on the indicated four-tori are algebraically independent as random variables, in the sense of no nontrivial polynomial relation. This does not assert independence in probability.

## 2. Local derivative recovery

For each $f\in\mathcal F$ translate [the six-vertex set](WILSON_FOUR_DIMENSIONAL_CHART.md#1-geometry) to its positive base. Write $E_f,F_f,H_f$ for the translated 41 output links, 104 affected faces and 204 links respectively. Include all 104 faces as formal variables, adding missing ones with zero dependence. Set
$$
        R_f=1+h^{-1}\max_{p\in F_f}|1-U_p|.
$$
This has Gaussian upper tails uniformly in the parameters for large values, by [the face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md), including the stationary limit. Let $\zeta_f$ be the indicator-dependent weight of [the certificate (2)](WILSON_FOUR_DIMENSIONAL_CHART.md#4-typical-configurations).

For $v=G(t)$ with $G$ of degree at most $m$ in the indicated face list, and $1\le p\le2$, the comparison is
$$
 \|\zeta_f R_f^{-103}(\partial_fG)(t)\|_p
                 \le [C(1+m)]^C h\,\||\nabla_{E_f} v|\|_p .            \tag{3}
$$
To prove it make independent left Cayley perturbations $q(h z_i)$ on $H_f$ at the initial field, $|z|\le1$. Take aligned frames on the good event of the certificate and the original frames otherwise. Every entry of the selected square matrix of scaled derivatives of the prices has modulus $\le C R_f$ at the changed field, since the product in a plaquette changes by at most $C h$. The bound is invariant under the fixed alignment. Its adjugate has norm at most $C R_f^{103}$ by the expansion of minors. The chain rule is exact on $E_f$, as no other plaquettes occur. Multiplication by the adjugate thus bounds the product of the determinant with $(\partial_f G)(t(z))$ by $C R_f^{103} h|\nabla_{E_f}v(U(z))|$.

Use [the half-ball polynomial argument](WILSON_LOCAL_JACOBIAN_TRANSFER.md#2-a-polynomial-bound-over-a-half-ball) in dimension 612. The determinant numerator now has degree at most 832 and coefficient norm bounded below by $c\zeta_f$. The scalar polynomial factor can be cleared with the $m$-th power of the product of the 204 Cayley denominators, since each face anywhere in the lattice uses each link at most once. The scalar numerator has degree at most $408m$, and at zero equals $(\partial_f G)(t)$. On any half ball the integrated product therefore controls $\zeta_f^p|(\partial_f G)(t)|^p$ up to a polynomial in $m+1$. Specifically use the inner radius $(1+m)^{-1/2}$, then a ball of relative radius $c(1+m)^{-3}$ near the maximum of the scalar numerator. The denominator product there is bounded by a numerical constant, the determinant coefficient loss under the first rescaling is at most $(1+m)^{416}$ and the second rescaling costs a fixed power by equivalence of polynomial norms in degree 832. These are precisely the steps in [the degree calculation](WILSON_LOCAL_JACOBIAN_TRANSFER.md#4-a-polynomial-cost-in-the-degree). Constants may be large.

Choose the half ball with nonnegative first variation of the conditional log density, given all links outside $H_f$. The second derivative cost is bounded by $C b h^2$ as in [the density calculation](WILSON_LOCAL_JACOBIAN_TRANSFER.md#3-integrating-in-the-wilson-probability). Expand the integral to the full ball after substituting the density at the changed field. Even if the initial alignment used some of the changed links, it is fixed for that initial field and the change back to the original perturbation coordinates preserves the ball and Lebesgue measure. At this stage the integral uses only the ordinary gradient length and the Wilson density, and the perturbed links in the original coordinates are $q(hz_i)U_i$. At fixed $z$ this preserves product Haar. This proves (3).

For $1\le q<p\le2$ write $1/r=1/q-1/p$. Then
$$
           \|\zeta_f^{-1} R_f^{103}\|_r\le [C(1+r)]^C.                \tag{4}
$$
Indeed $R_f$ has $2r$-type moments with polynomial growth even after taking a fixed power, while $\|\zeta_f^{-1}\|_{2r}\le1+C h^{-728} e^{-c/(2rh^2)}\le [C(1+r)]^C$ by maximizing in $h$. Therefore in (3) we may remove the weight while replacing the left exponent by $q=s_j$ and the right by $p=s_{j-1}$, still with a polynomial cost in $m$, since $r\le8m^2$.

## 3. Summation and iteration

There is bounded overlap in the sets $E_f$. Thus the sum over $f$ of the squared right norms in (3) costs at most a constant times the squared $L^p$ norm of the entire gradient length, by the same Minkowski inequality as in [the spatial argument](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md#2-one-step-with-a-small-change-of-exponent). The gradient is supported on $B$.

For the first step use the variance bound for degree $4m$ on the links in $B$. The proof of [the projected gradient estimate](WILSON_PREDICTABLE_SLICE_GRADIENTS.md#2-choosing-the-simultaneous-moving-sets) works with at most twelve color classes, separating four link axes and taking the sum of the three transverse colors modulo three. At each retained class and circle direction the angles are independent tilted circles with amplitude at most $6b$. Subtract the conditional mean given the exterior of $B$ in the weighted divergence identity. The 36 families give
$$
         h^2\|\nabla g\|_2^2\le
             36h^2[6b+(4m+2\sqrt{48mb})^2]\,\mathcal V_B(g).
$$
For later steps the proof of [the reverse-moment bound (3)](WILSON_CIRCLE_REVERSE_MOMENTS.md#4-gradient-for-the-original-wilson-marginal) with those same classes gives $h\||\nabla v|\|_p\le C(1+m)\|v\|_p$ on the exponent list. Iterate the unweighted (3) for all ordered derivatives as in the spatial case. This gives (1).

The constants above do not yield a bound on how errors in a general polynomial approximation compare with its degree or support count. No continuum approximation of all physical low-energy states at those costs is used or established.
