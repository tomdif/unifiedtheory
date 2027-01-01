# Comparing all eight Wilson sectors with tests blind to the three center signs

27 December 2026 (New York) · Finite proof for review · [Full lag bound](WILSON_LAG_BALANCE.md) · [Projection and twists](WILSON_NEUTRAL_TUBES.md#2-projection-extraction-and-continuation) · [Entropy implication](WILSON_QUOTIENT_ENTROPY.md)

## 1. The precise invariance

Use the ordinary periodic $SU(2)$ Wilson law at time length $s$ divisible by 16. Write $Q$ for the real symmetric positive semidefinite transfer in Perron units, including gauge averaging, and $K_l$ for its kernel at positive integer lag $l$. It commutes with the elementary electric center flips $G=(\mathbb Z/2)^3$ on a complete spatial cut. These multiply links piercing the corresponding spatial seam by $-1$. Different homologous choices agree on gauge orbits. This action has eight real characters $\chi$, including the trivial one denoted by $0$. Put
$$
  P_\chi=|G|^{-1}\sum_{g\in G}\chi(g)U_g,\qquad
          K_{l,\chi}(x,y)=|G|^{-1}\sum_g \chi(g) K_l(x,gy).
$$
The second expression is the kernel of $Q^l P_\chi$. In particular $K_{l,0}>0$ and $|K_{l,\chi}|\le K_{l,0}$. Use
$$
 z=\operatorname{Tr}Q^s,\quad z_\chi=\operatorname{Tr}(Q^s P_\chi),
       \qquad r_\chi=z_\chi/z,\qquad r_0\ge1/8.
$$
The last inequality follows by retaining the identity in the average of positive twisted integrals. The ordinary vacuum belongs to the neutral sector. In a simultaneous real eigenbasis let $p_i=\lambda_i^s/z$ be the ordinary thermal probabilities, retaining positive eigenvalues, and $p^0$ their conditioning on the neutral sector.

For $0<l<s/2$ measure the supremum $D_l$ of the covariance of $f(X_0,X_l)$ and $f(X_{s/2},X_{s/2+l})$, with real symmetric $|f|\le1$. Require gauge invariance and **independent** invariance under $G$ on the two records, so $f(gx,g'y)=f(x,y)$ for every $g,g'$. We do not drop charged states from the measure. This quotient keeps local plaquette traces, among other data. It does not amount to replacing each individual link by its adjoint.

### The immediate neutral estimate

The positive-kernel transfer $Q P_0$ on the quotient gives a second law with its own period-$s$ trace $z_0$. Denote the analogous supremum there by $D_l^0$. Then
$$
                            r_0 D_l^0\le D_l.                     \tag{1}
$$
Indeed for an allowed $f$ let $A$ have kernel $f K_l$. The neutral compression has kernel $f K_{l,0}$. For $a$ the full mean, the original covariance is
$$
        z^{-1}\sum_{i,j} |(A-aQ^l)_{ij}|^2
                        \lambda_i^{s/2-l}\lambda_j^{s/2-l}.
$$
Restrict to two neutral indices, and minimize their sum over $a$ at the neutral mean. This proves (1). It also applies to test functions on a single cut obtained by symmetrizing. The neutral kernel is strictly positive and obeys the ordinary bridge composition laws for every positive integer step.

## 2. A quotient likelihood bound for an arbitrary sector

Let $\mu_l$ be the actual law of the pair at lag $l$. On $G$-invariant readings it has the same integrals as the symmetrized density $Z_l/z$, where
$$
              Z_l=\sum_\psi K_{l,\psi}K_{s-l,\psi}>0 .
$$
These products are pointwise. Orthogonality gives $Z_l=|G|^{-1}\sum_g K_l(x,gy)K_{s-l}(x,gy)$. Let $V$ be a real spectral multiplier supported on sector $\chi$, constant on each energy within that sector, with $|V_i|\le1$. Define
$$
           C_l(V)=\frac{K_{l,\chi}[Q^{s-l}V]}{Z_l}.
$$
Here $V$ in the bracket is the diagonal operator. Both factors in the numerator transform by $\chi$ on an endpoint, making the product an allowed symmetric invariant reading. For the multiplier $I_\chi$ of a whole sector, write $C_l(\chi)$ as shorthand. We have
$$
 \boxed{\quad \int|C_l(V)-p(V)|\,d\mu_l
                          \le\sqrt{D_l\,\operatorname{Var}_p V} .\quad}       \tag{2}
$$
To see this take the sign of the difference on the left as $f$. Its integral against that difference is unchanged on removing the finite group average of both densities, since the sign itself is independently invariant. It is therefore
$$
           z^{-1}\sum_i(A-aQ^l)_{ii}\lambda_i^{s-l}(V_i-p(V)).
$$
Cauchy–Schwarz and the diagonal part of the preceding covariance give (2). The ratios need not be positive in charged sectors. The sign test uses only the original positive probability.

## 3. Two neighboring lags compare the tails

Take $h=s/4,\ l=h-u$ with $0<u<h$ even. Assume that the common mass of $\mu_h,\mu_l$ is at least $7/8$, and $D_h,D_l\le D\le10^{-30}$. Put
$$
    X_i=-s\log\lambda_i,\quad W_i=X_i+\log z_0,\qquad L=2s/u .
$$
For a real threshold $c$ let
$$
       T^+_i=(1+e^{2(W_i-c)/L})^{-1},\qquad T^-_i=1-T_i^+ .
$$
For all thresholds with $p^0(T^+)\ge1/2$ we claim
$$
             \boxed{\quad p(T^-)\le
                        1600\,[p^0(T^-)+8\sqrt D] .\quad}          \tag{3}
$$
The measured covariances are on pairs of ordinary cuts. In particular there is no need to measure the probability of winding under a changed action.

Write $C_h^+(\chi)=C_h(I_\chi T^+)$ and $C_l^-(\chi)=C_l(I_\chi T^-)$. Set $\phi_v=K_{v,\chi}/K_{v,0}$. The identity $T^+_i=e^{(u/s)(c-\log z_0)}\lambda_i^u T^-_i$ gives **pointwise**
$$
        \phi_h C_l^-(\chi) C_h^+(0)
                 = \phi_l C_h^+(\chi) C_l^-(0).                   \tag{4}
$$
This follows by multiplying out, using $s-h+u=s-l$. No division by a possibly vanishing charged kernel is used.

For each fixed $\chi,c$, consider the six quantities
$$
           C_h(\chi),\ C_h(0),\ C_h^+(\chi),\
                  C_h^+(0),\ C_l^-(\chi),\ C_l^-(0).
$$
By (2) the sum of their absolute deviations from the corresponding thermal means integrates to at most $6\sqrt D$ on the common part of the two measures. Hence there is a point where each deviation is at most $\delta=8\sqrt D$, also when $D=0$. If $r_\chi<2\delta$ the sector contributes at most $2\delta$ to the target. Otherwise, for $r_\chi>0$, at this point
$$
  |\phi_h|\ge |C_h(\chi)|/C_h(0)\ge r_\chi/4,\qquad
  C_h^+(0)\ge 1/32,\qquad |C_h^+(\chi)|\le 3r_\chi/2 .
$$
Here the first comparison uses $|K_{s-h,\chi}|\le K_{s-h,0}$. The second uses $r_0\ge1/8$. By (4) and $|\phi_l|\le1$ we obtain
$$
         p(I_\chi T^-)\le 192\,p(I_0T^-)+193\delta .
$$
The zero-mass case is immediate. Summing over eight sectors proves (3).

The proof uses the two tested lags. Conditional interpolation inside a longer arc respects simultaneous center flips but might read the relative center sign of the two outer endpoints. We have not assumed monotonicity between the two independently invariant suprema $D_l$ and $D_h$. Within the genuine neutral transfer there is no such issue.

The same method works for other finite elementary abelian two-groups with modified constants. The number eight here stays fixed at all cutoffs. The [next estimate](WILSON_QUOTIENT_ENTROPY.md) uses (3) only to prevent a large entropy hidden outside the neutral sector.
