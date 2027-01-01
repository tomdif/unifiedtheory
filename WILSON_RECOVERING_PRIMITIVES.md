# Recovering a small primitive from bounds for the smoothed curls

29 December 2026 · Deterministic proof for review · [Chart induction](WILSON_EXTENDING_THE_CHARTS.md)

## 1. Statement

Take a cube $P$ of side $L\ge2$, and work in a larger chart with all required margins of fixed multiples of $L$. Let $g>0$ and suppose the scaled link logs $a$ there satisfy
$$
 D^*a=0,\qquad a=d^*\Psi,\qquad
                  \|a\|_\infty+\|\Psi\|_\infty\le A,\quad A\ge1 .
$$
Use $\ell_L=\log(2L)$ and an integer $J$ with $L\le 2^J<2L$. In a fixed collar of $P$ assume, for the [filters of the shell calculation](WILSON_SMOOTH_LINK_SHELLS.md#1-filters),
$$
      2^{2j}|(d M_j a)_f|\le E\qquad(0\le j\le J),\qquad E\ge1       \tag{1}
$$
at every needed face, in every orientation. All required collars and the chart margin can be chosen with absolute multiplicative constants. If
$$
             g A\le c,\qquad
             g\ell_L^{10}(E+g A^2)\le c
$$
for a sufficiently small absolute $c$, then the connection restricted to $P$ has a rooted open Coulomb representative with scaled logs $a'$ and canonical primitive satisfying
$$
          \boxed{\displaystyle
 \|a'\|_\infty+\|T_P^*a'\|_\infty\le C\ell_L^6(E+g A^2).}           \tag{2}
$$
Here $T_P=d_P^*\Delta_{2,P}^{-1}$. No margin is needed at the walls of the output $P$.

## 2. Scales through $L$

Let $n=2^{j+1}$ and use the shell polynomial $D_n^{\rm av}$. The multiplier
$$
           H_j=(1-D_n^{\rm av})^2/\lambda
$$
has range $O(n)$ and absolute row sum $\le C n^2\sqrt{\log(2n)}$. Indeed its squared Fourier integral is $O(\log(2n))$ by $|H_j(p)|\le C\min(n^4|p|^2,|p|^{-2})$. Use Parseval and Cauchy–Schwarz on its support. Since $M_j-M_{j+1}=\lambda H_j M_j$, on the interior stencils
$$
              a=d^*\Phi+z,\qquad
      \Phi=\sum_{j<J} H_j d M_j a,\qquad z=M_J a .                  \tag{3}
$$
The sum begins at zero. This identity follows from $d^*d a=\Delta a$ and uses no inverse operator at a wall. By the absolute row sums and (1) we obtain
$$
    |\Phi|\le C\ell_L^2 E,\qquad
        |z|\le C A/L,\qquad |dz|\le C E/L^2 .
$$
For the middle bound move a difference onto $M_J$ by $a=d^*\Psi$.

## 3. The low field

For each vertex $y$ of $P$ take $\zeta_y$ to be the additive integral of $z$ along the coordinate path from its lower corner to $y$, in increasing coordinate order. Then
$$
       |\zeta|\le C A,\qquad |D\zeta|\le C A/L,\qquad
                           |D\zeta-z|\le C E/L.
$$
For the third bound move one appended step to its prescribed position with at most $3L$ elementary square interchanges, each costing at most $C E/L^2$. For the second use the third if $E\le A$ or the bound $|dz|\le C A/L^2$ in the same argument, from the second differences of $M_J$ acting on $\Psi$. Apply the group rotation $h_y=\exp(g\zeta_y)$ in the original chart. Write $O_y=\operatorname{Ad}_{h_y}$, so $|D O|\le C g A/L$. The new scaled log on $e=yz'$ is
$$
       g^{-1}\log(h_y e^{g a_e}h_{z'}^{-1})
                        = O_y a_e-D\zeta_e+O(g A^2/L).
$$
Indeed at zero vertex difference the answer is exactly $O_y a_e$. In the difference argument the derivative of the unscaled log differs from minus identity by $O(gA)$ throughout the increment, by smoothness. Also $|(O_y-I)z_e|\le C g A^2/L$.

Use (3) and [the product rule](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) for $O_y d^*\Phi$. At the wall simply put all omitted incidences in a one-layer residual. The scaled log after the rotation has the form
$$
        d_P^*\Phi'+v,\qquad |\Phi'|\le C\ell_L^2 E,\qquad
          |v_e|\le C\ell_L^2(E+g A^2)
                         ({\bf1}_{\partial P}(e)+L^{-1}).          \tag{4}
$$
Indeed the product-rule error is bounded by $C g A\ell_L^2 E/L$, the gradient mismatch by $C E/L$, and the other errors by $C g A^2/L$. The unscaled logarithm in (4) is small by hypothesis.

## 4. Correction through the wall

For clarity extend [the wall contraction](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart) to a residual bounded by $t({\bf1}_{\partial P}+L^{-1})$, where $t=C_0 g\ell_L^2(E+g A^2)$ controls the sizes of the unscaled log and primitive in (4). In the norm $N(\eta)=\sup_e\rho(e)|D\eta_e|$ of that proof take a ball of radius $C_1\ell_L t$ for the vertex correction. The contribution at zero has norm at most $C\ell_L t$ by the boundary sum and $\sup_e\rho(e)\le C L$ with the $D J_P$ absolute row sum $C\ell_L$. The new bulk part of the rotated residual has Lipschitz bound at most $C\ell_L t/L$ pointwise in this norm, hence $C\ell_L^2 t$ after applying $J_P$ and taking $N$. With the enlarged ball, the other estimates there give Lipschitz constant at most $C_{C_1}\ell_L^3 t$. This is small by the hypothesis, after choosing $C_1$ first. On the ball $\|\eta\|_\infty\le C_{C_1}\ell_L^2 t$ by the weighted paths. This yields a fixed point and exact transversality.

The corrected log is bounded by $C\ell_L t$ in unscaled size. For the primitive use the logarithmic absolute row sum of $T_P^*d_P^*$, $T_P^*D=0$, the $C L$ row sum of $T_P^*$ on the $t/L$ part, and the $K_3$ sums at the walls or against $1/\rho$ as in that proof. The nonlinear residual after subtracting the gradient and the adjoint curl is bounded up to the initial rotated residual by $C\ell_L^3 t^2/\rho(e)$. Hence the primitive costs at most $C(\ell_L t+\ell_L^5 t^2)$ in unscaled size. Divide by $g$ to get (2), allowing the extra logarithms. Small primitive uniqueness applies after rooting. The preliminary rotation and the larger chart were used only to prove existence of this small representative.

