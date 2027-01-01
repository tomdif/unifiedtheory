# The Wilson spatial square for conditional variations

27 December 2026 (New York) · Proof for review · [Geometry](WILSON_RELATIVE_WILSON_EDGES.md) · [Derivative tests](WILSON_INTERIOR_WARD_TESTS.md)

## 1. Relative expansion

Use the geometry, event, norms and parameters of [the free link calculation](WILSON_RELATIVE_WILSON_EDGES.md) and the coefficients $\mathcal A,B^0,B^1,W,R,C$ of [the spin expansion §§1–2](WILSON_SPIN_EXPANSION.md#2-coefficients). Define $Jq=-\sum_i S_i^*q_{ii}$. The following are regular-event estimates, uniform on fields with $D_I^* f=0$:
$$
 \begin{aligned}
     bH_U(f)&=\|q\|^2+2\langle q,W f\rangle+
                   m^{-4}\sum_x C_x(f_x)+O(\sqrt h\,A^3)\mathcal E,\\
     \|Jq+R f\|&\le C\sqrt h\, A^2\sqrt{\mathcal E},\\
     bH_U(f)&\ge c(\|q\|^2+\|G\|^2)-C'\|f\|^2 .
 \end{aligned}                                                       \tag{1}
$$

For the kinetic term, $G=q+\Pi\mathcal A f$ up to an error of norm $C h(A\|q\|+A^2\|f\|)$ by expanding each retained transport. Removing $\Pi$ on $\mathcal A f$ costs at most $C A\sqrt h\sqrt{\mathcal E}$ by [the trace bound (2)](WILSON_RELATIVE_WILSON_EDGES.md#3-trace-and-products). In the spin part of [the relative identity (1)](WILSON_RELATIVE_WILSON_EDGES.md#2-exact-removal-of-the-end-terms) the differences in $B^0$ were all retained. For the leading $8h^{-1}Z_{ij}\cdot(f_i\times f_j)$, the product identity used for $B^1$ still holds:
$$
       h^{-1}\delta_\ell(f_i\times f_j)=
             q_{\ell i}\times f_j+f_i\times q_{\ell j}
                                   -h q_{\ell i}\times q_{\ell j}.
$$
Indeed for $\ell=i$ any omitted nonzero jump of $f_i$ would multiply $S_i f_j$, which vanishes there because the shifted $i$ coordinate is $0$ or $m+1$. Interchange $i,j$ for the other case. Thus the same ordinary summation by parts gives $B^1$ exactly to first order. The remaining errors of [the finite-product expansion (3)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#3-quantitative-expansion) cost $C h A^3\mathcal E$ using the retained differences. This proves the first line.

For the second, $Jq$ equals the ordinary scaled divergence on $I$ and vanishes off $I$. At interior vertices the shifted-back incoming $f_i$ differs from the outgoing $f_i$ by a retained difference. Expanding the constraint gives the bound $C h(A\|q\|+A^2\|f\|)$ for the interior error. Outside, $R f$ costs at most $C A\sqrt h\sqrt{\mathcal E}$ by the trace bound.

For coercivity apply [the tile and product bounds](WILSON_RELATIVE_WILSON_EDGES.md#3-trace-and-products). The mixed term costs at most $C\|q\|(\|f\|+A s\sqrt h\sqrt{\mathcal E})$, the local quadratic at most $C(\|f\|+A s\sqrt h\sqrt{\mathcal E})^2$. Use Young's inequality and $A s\sqrt h=o(1)$, and bound $G$ by its expansion. This proves (1).

## 2. Local gradient projection

Use the full lattice, scalar $\Delta=\delta^*\delta$, $H=1-\Delta/16$, $p_n=1-H^n$, $L_n=\sum_{a=0}^{n-1}H^a/16$, $P_n=\delta L_n\delta^*$, and put
$$
       U_n=P_n W f,\qquad r_n=R f-J U_n,\qquad V_n=P_n J^*r_n .
$$
These are full stencils on products of the zero-extended $f$ and the local coefficients. All bounds in [the finite projection (3)](WILSON_FINITE_SPIN_PROJECTION.md#2-quantitative-gaussian-tails) hold here with the relative $\mathcal E$. Indeed the arguments in §§1–2 of that calculation use just the tile estimates and frozen Fourier symbols, with replacement error now $C n^4(s^{-1/1000}+\sqrt h\, s A^2)\mathcal E$ by (3) of the geometry note.

The array $q$ can fail to be a full gradient. Its defect
$$
                       d=(p_n-P_n)q
$$
has norm at most $\|q\|$ by the Fourier multiplier bound and is supported in the strip $E_{C n}$. In fact the filter kills the full gradient and has range $C n$, while the difference from a full gradient lies on the deleted jumps. In the following pairings it suffices to use
$$
     |\langle d,W f\rangle|+|\langle d,J^* r_n\rangle|
              \le C n^2 A\sqrt{nh}\,\mathcal E .                    \tag{2}
$$
Each second factor is a bounded range sum of coefficients times $f$ with range $C n$ and total absolute weight at most $C n^2 A$, so on this strip apply the trace estimate to the shifted $f$.

We have
$$
 \begin{aligned}
     \langle q,W f\rangle
       &=\langle q,U_n\rangle+\langle q,H^n(W f)\rangle+\langle d,W f\rangle,\\
     \langle q+U_n,V_n\rangle
       &=\langle J(q+U_n),p_n r_n\rangle-\langle d,J^*r_n\rangle,\\
     \|V_n\|^2&=\|p_n r_n\|^2 .
 \end{aligned}
$$
The second line uses that $U_n$ itself is a full gradient, the third uses the full-space identity $JPJ^*=1$ for the ordinary gradient projection $P$. Put $e=Jq+R f$. Then $J(q+U_n)=-r_n+e$. From (1), (2), the bounds $\|H^n(W f)\|^2+\|H^n r_n\|^2\le C n^{-1}\mathcal E$, $\|r_n\|^2\le C\mathcal E$ and $2p_n-p_n^2=1-H^{2n}$ we obtain
$$
 \begin{aligned}
    b H_U(f)
       &=\|q+U_n+V_n\|^2-\|U_n\|^2+\|r_n\|^2+
                       m^{-4}\sum_x C_x(f_x)+O(n^{-1/2})\mathcal E\\
       &=\boxed{\ \|q+U_n+V_n\|^2+
                   (3/2-36G_4)\|f\|^2+O(n^{-1/2})\mathcal E\ } .     \tag{3}
 \end{aligned}
$$
The constant is the same frozen Gaussian value from the finite projection. This step never bounds the norm of the deleted jumps divided by $h$. Such a bound would in general diverge.

