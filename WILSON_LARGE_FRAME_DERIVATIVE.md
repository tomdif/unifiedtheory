# The linearized Coulomb equation with a small primitive

29 December 2026 · Proof for review · [Open product rule](WILSON_PRIMITIVE_GAUGE.md) · [Large chart](WILSON_CHART_ASSEMBLY.md)

## 1. Exact first differential

Take a fixed open cube of side $L$ with gradient $D_0$, $J=(D_0^*D_0)^\dagger D_0^*$, $P_1=I-D_0J$, curl $d$ and $\lambda=\log(2L)$. In a Coulomb frame use **unscaled** principal logs $u_e=g a_e$, $g>0$ and assume
$$
          u=d^*\Theta,\quad
     t=\|u\|_\infty+\|\Theta\|_\infty,\qquad t\lambda\le c.           \tag{1}
$$
The tangent velocity $h_e$ is in moving coordinates, acting from the left with speed $g$. A mean-zero vertex rotation with speed $g\zeta$ restores the section infinitesimally. At one link $e=yz$, set $A_e w=u_e\times w$, $C_e=I+\alpha(|u_e|) A_e^2$ with $\alpha(r)=(1-r\cot r)/r^2$, $\alpha(0)=1/3$. The scaled log derivative before subtracting the root is
$$
 \begin{aligned}
 \dot a_e
    &=(C_e-A_e)(h_e+\zeta_y)-(C_e+A_e)\zeta_z\\
    &=h_e-(D_0\zeta)_e+E_e,\\
 E_e&=(C_e-I-A_e)h_e-(C_e-I)(D_0\zeta)_e-A_e(\zeta_y+\zeta_z).
 \end{aligned}                                                       \tag{2}
$$
Indeed differentiate $\cos r+\sin(r)u/r$. In the direction parallel to $u$ the log derivative is identity. On the orthogonal plane the left-multiplication derivative is $r\cot r$ times the identity minus $u\times$, while the right-multiplication derivative has the opposite skew term, by imaginary quaternion multiplication. This gives (2), where $D_0$ takes head minus tail.

The mean-zero equation is $\zeta=J(h+E)$. Regard $-A_e(\zeta_y+\zeta_z)$ as a multiplier of $u_e$ by the endpoint sum of $\zeta$ in the cross product. By [the product rule](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube), using a tail multiplier plus the endpoint difference, the term is an adjoint curl plus a bounded local linear combination of gradients of $\zeta$, with coefficients at most $C t$. Since $Jd^*=0$, the exact equation becomes
$$
           \zeta=J(Mh+\Lambda D_0\zeta),\quad
       M=C-A,\qquad |\Lambda_{el}|\le C t\,{\bf1}_{|e-l|\le C}.      \tag{3}
$$
The $(C-I)$ term with norm $O(t^2)$ is included in $\Lambda$. No undifferentiated unknown rotation remains in the feedback.

## 2. Inverse kernels

For a general link source $q$, write $\mathcal J q$ for the mean-zero solution of $z=J(q+\Lambda D_0 z)$. Then
$$
 \boxed{\displaystyle
     |\mathcal J(y,j)|\le C K_3(y,j),\qquad
     |D_0\mathcal J(e,j)|\le C K_4(e,j).}                          \tag{4}
$$
Use the norm $\sup_e |(D_0 z)_e|/K_4(e,j)$ for a single source at $j$. Since $D_0J$ is bounded entrywise by $C K_4$ and $K_4*K_4\le C\lambda K_4$ on the cube, the gradient feedback in (3) contracts by a factor at most $C t\lambda<1/2$. This gives the gradient estimate and the field estimate follows from $K_3*K_4\le C\lambda K_3$. The same argument by subtraction gives bounds $C t\lambda K_3,C t\lambda K_4$ for the differences of the two kernels from $J,D_0J$, respectively. The same conclusions hold for the actual $\mathcal J M$ in (3), since $M-I=O(t)$ is diagonal in the links.

Invertibility in the mean-zero slice gives smooth local sections by the finite-dimensional implicit function theorem. Under [the large chart hypotheses](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion) take $\Theta=T^*u$. Uniqueness of the rooted section on the enlarged chart identifies the local choices. The rotation at a fixed root $o$ is held constant by subtracting $\zeta_o$ from all generators. This subtracts $g[\zeta_o,a_e]$ in the log derivative, the derivative of a common conjugation.

## 3. Raw derivatives on the large chart

Let $D_j$ denote the scaled left derivative on a raw link and $r_j$ the rotation to moving coordinates at its tail. In (2) use $h$ supported at $j$ on a unit vector transported by $r_j$. In the Wilson law of [the assembly proof](WILSON_CHART_ASSEMBLY.md#1-size-and-assertion), (4) and the bounded individual moments give
$$
 \begin{aligned}
    \zeta_y&=J(y,j)h_j+O_p(g K_2(y,j)),\qquad
                    |\zeta_y|\le C K_3(y,j),\\
    D_j a_l&=P_1(l,j)h_j+
            O_p\big(g[\lambda K_3(l,j)+K_3(o,j)]\big),\\
    D_j F_i&=d(i,j)h_j+
            O_p\big(g[K_3(i,j)+K_3(o,j)]\big).
 \end{aligned}                                                       \tag{5}
$$
Indeed from (2) $E_l=O_p(g K_3(l,j))$, so $J E$ costs $C_p gK_2$ by convolution, and $P_1 E$ costs $C_p g\lambda K_3$. The root correction uses the absolute bound in (4). For the face use the exact frozen derivative and the endpoint bracket in [the local score formula (2)](WILSON_LOCAL_ACTION_SCORE.md#2-the-trace-improvement-and-the-score) with the same root subtraction. All these estimates use only the **individual** log and face moments. At the largest distances the separate absolute estimate on $\zeta$ in (5) can be sharper than using the displayed expansion.

The smooth cutoffs used for probability arguments can act on the squared Euclidean magnitudes of each $u_e$ and $(T^*u)_f$ at thresholds between $B^{-\delta}$ and $3B^{-\delta}$ in unscaled magnitude. Use smooth products equal to one inside a smaller threshold. Their supports have a margin to the larger uniqueness region. Compactness of the configuration and vertex spaces and the small log coordinates allow extension by zero, since limit points of a smaller closed chart are in the larger open chart. Derivatives of fixed order have polynomial bounds by (2)–(4), differentiation of the implicit equation and the polynomial number of variables and scale factors. For an explicit differentiation rule, differentiating $\zeta=J(h+E)$ with any other raw input gives
$$
   D_j\zeta=\mathcal J\left(M D_j h+
             (\partial_u E)[D_j u]\right),                         \tag{6}
$$
where $\partial_u E$ holds the velocities fixed. Terms coming from differentiating the velocity slots of the two generators give exactly the same $\Lambda D_0(D_j\zeta)$ after $J$. Formula (6) consequently holds for field-dependent moving inputs, including inputs defined in another chart before changing frame. In the source at $e=yz$ the second term has bound
$$
              C g |D_j a_e|(|h_e|+|\zeta_y|+|\zeta_z|).
$$
All higher fixed derivatives follow similarly by recursion inside the chart. In particular cutoff derivatives supported on the exceptional events have negligible moment costs. One works with the smooth internal section on the cube. The construction on auxiliary local boxes was used only to bound the probability of its domain.

