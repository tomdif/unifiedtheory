# An unweighted local rate and a finite sine expansion

28 December 2026 · Wilson operator inequality · [Original weighted proof](WILSON_PATCH_GAP.md) · [Reference-cube criterion](WILSON_REFERENCE_LINK_GAP.md) · [Rational checks](scripts/wilson_wave_cone_checks.py)

## 1. A large-patch implication

Consider a four-dimensional Wilson torus with $V$ sites, periods at least $2L+4$ and $L\to\infty$. Work on the ordinary equilibrium probability. Let $Q_e=1-\mathbb E_e$ for one-link heat baths and $H=\sum_e Q_e$. For each translate $z$ take the links with at least one endpoint in the translated vertex set $\{1,\dots,L-1\}^4$. Write $H_z^0$ for the sum of the corresponding $Q_e$ with **unit** coefficients and $V_z(h)$ for the mean conditional variance given all other links.

Suppose for every real $|h|\le1$ and every $z$,
$$
                  V_z(h)\le\frac{L^2}{b}\langle h,H_z^0 h\rangle
                                      +\delta .                    \tag{1}
$$
The dimensionless $b$ in this note is a local rate coefficient, not the bare Wilson coupling. Put $B=L^2 H$. For $b=10$ and all sufficiently large $L$,
$$
         \boxed{\displaystyle
              \|Bh\|^2\ge\tfrac13\langle h,Bh\rangle
                                        - C(V/L^4)\delta .}       \tag{2}
$$
Any fixed $b\ge9.443$ gives some strictly positive coefficient in place of $1/3$. A coefficient is given below as a function of $b$. This is an implication between inequalities, with (1) still open at the physical scale. It uses a nonconstant multiplier only in the proof. It does not require updates with varying physical rates.

## 2. Summing the translated forms

Let $p$ be smooth on the closed unit cube, zero on every face, invariant under axis permutations and each coordinate reflection about $1/2$, with positive integral. Extend by zero. Write
$$
        I=\int p,\qquad M=\int p^2,\qquad J=\int|\nabla p|^2.
$$
Set $v(x)=p(x/L)$ on the patch and zero off it, $w(e)=(v(x)+v(y))/2$ for endpoints $x,y$. Signed $v$ is allowed. Set $H_z=\sum_e w(e-z)Q_e$, $S=\sum_x v(x)$, and $m=L(L-1)^3$ the number of translates containing a given oriented link. Indeed the transverse coordinates have $L-1$ choices and the axial coordinate has $L$ choices. Then
$$
       \sum_z H_z=S H,\qquad \sum_z H_z^0=m H.
$$
The vector $H_z h$ is orthogonal to functions of the exterior. Comparing it to $\kappa$ times the residual after predicting $h$ from the exterior gives
$$
    \sum_z\|H_z h\|^2\ge
    (2\kappa S-\kappa^2 m L^2/b)\langle h,Hh\rangle
                                        -\kappa^2 V\delta .
$$
Take $\kappa=bS/(mL^2)$. The leading factor becomes $bS^2/(mL^2)$.

For the upper bound put $R(u)=\sum_x v(x)v(x+u)$ and use
$$
   D=(R(0)+R(e_1))/2,\quad O=(R(e_1)+R(e_1+e_2))/2,\quad
   A=(D+O)/2,\quad \tau=(D-O)/(2O).
$$
Here $e_i$ are unit coordinate vectors. For large $L$ the four overlaps are positive and $\tau>0$. As in [the overlap argument](WILSON_PATCH_GAP.md#matching-both-types-of-noncommuting-pairs), add $\tau\sum_{z,j}\|H_{z,j}h\|^2$, with $H_{z,j}$ the part in direction $j$. The diagonal coefficient is then $(1+\tau)D$. The two types of cofacial pairs have **exactly** the same coefficient $A$. The opposite links use $(1+\tau)O=A$ and perpendicular links meeting at a vertex have the four offsets giving $A$.

We verify the remaining coefficients without needing monotonicity of the chosen profile. For any fixed integer offset $u$,
$$
      R(0)-R(u)=\frac{J}{8}L^2 |u|_2^2+o(L^2).                    \tag{3}
$$
Indeed use half the squared norm of the translated difference. Symmetry makes the four integrated squared derivatives equal, with all cross integrals zero. The zero extension is Lipschitz. At distance $O(|u|/L)$ of a face the squared first difference is $O(|u|^2/L^2)$, contributing only a vanishing relative boundary error. More generally the same estimate with remainder $o(L^2|u|^2)$ holds along any sequence $1\le |u|=o(L)$. This follows by Taylor expansion away from that layer, uniformly in the unit direction, and Riemann sums of the matrix of first derivative products.

For shifts whose length divided by $L$ stays bounded below the loss is bounded below by a fixed multiple of $L^4$ along the sequence. To see this, take shortest representatives. Beyond the support there is no overlap. Otherwise pass to convergent rescaled shifts and use strict Cauchy–Schwarz for a nonzero compactly supported function and its nontrivial translate on $\mathbb R^4$. There is at most one overlapping image by the period condition. Thus any sequence of link pairs with overlap within $O(L^2)$ of $R(0)$ must have bounded displacement. This also holds for the four endpoint averages and after multiplication by $1+\tau=1+O(L^{-2})$.

For bounded displacements the average squared endpoint distance equals squared midpoint distance plus $1/2$. For distinct parallel links this average is at least $3/2$, with equality for nearest transverse translates or consecutive collinear links. For perpendicular links it is at least 1, with equality only for links meeting at a vertex. Hence by (3) the only possible positive excess over $A$ on distinct pairs is $o(L^2)$ on the two consecutive collinear neighbors. Indeed all patterns with a strictly larger distance are eventually below $A$, by the preceding bounded-displacement argument. On commuting pairs $\langle Q_e h,Q_f h\rangle=\|Q_eQ_f h\|^2\ge0$ and any excess can be bounded with twice the inner product at most the sum of the squared norms. We have proved
$$
      \sum_z\|H_z h\|^2\le A\|H h\|^2+
           [(1+\tau)(D-O)+o(L^2)]\langle h,Hh\rangle .
$$
Now $S/L^4\to I$, $A/L^4\to M$, $(D-O)/L^2\to J/8$. Combining with the lower bound and multiplying by $L^4/A$ gives (2) with **any** positive coefficient strictly less than
$$
                    c_p(b)=\frac{b I^2-J/8}{M}.                   \tag{4}
$$
The scaled error is $L^4\kappa^2 V\delta/A=O_b((V/L^4)\delta)$ for fixed profile. None of the upper estimates used a sign for noncommuting pairs.

## 3. Choosing the multiplier

Use the orthonormal Dirichlet sine products $\phi_k(x)=4\prod_{j=1}^4\sin(\pi k_j x_j)$. For odd positive components at most 31 set
$$
      a_k=\int\phi_k=\frac{64}{\pi^4\prod_j k_j},\qquad
      p=\sum_k\frac{a_k}{\pi^2 |k|^2}\phi_k .
$$
The profile has all required symmetries. Orthogonality gives
$$
 I=J=\frac{4096}{\pi^{10}}\sum_k\frac{1}{|k|^2\prod_j k_j^2},\qquad
 M=\frac{4096}{\pi^{12}}\sum_k\frac{1}{|k|^4\prod_j k_j^2}.
$$
Using $\pi<355/113$ gives
$$
               \frac{1}{8 I}<9.44260,\qquad
                 c_p(10)>.33352>1/3 .
$$
For clarity $c_p(b)=(I^2/M)(b-1/(8I))$ and $I^2/M$ decreases with $\pi$ in this expression. The [rational verification](scripts/wilson_wave_cone_checks.py) groups permutations and checks these statements including a bound for $\pi$ by the alternating arctangent series. This proves the announced thresholds.

Within (4) the infimum of the required local coefficient is obtained in the infinite expansion. In fact the Dirichlet solution $-\Delta u=1$ has the same series without truncation, converging in $H^1_0$. For any competitor $I^2=(\int\nabla p\cdot\nabla u)^2\le J\int u$. Finite truncations approach equality and have the required boundary regularity. This only optimizes this particular translation argument, not the true critical relaxation coefficient.

