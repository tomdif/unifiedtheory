# Derivatives on both sides of one time in the Wilson interpolation

29 December 2026 · Proposed proof for review · [Color estimate](WILSON_STRETCHED_COLOR_COST.md) · [Earlier formula for later tests](WILSON_JOINT_FUTURE_EQUATION.md) · [Rotation calculation](WILSON_LOCAL_ROTATION_IDENTITY.md)

## 1. An identity with an arbitrary earlier test

Use the joint fields $Z_s=(M_s a+\eta_s,c_s,\bar c_s)$ on the open Wilson chart, the left derivatives, parity $p_i$ of coordinate $i$, and the functional $\mathbb J$ of [the joint interpolation](WILSON_JOINT_FUTURE_EQUATION.md#1-the-identity). In particular the odd tilt is normalized given $a$. Take $\mathbb J_\chi[U]=\mathbb J[\chi U]$ for a smooth cutoff inside the chart, and $\chi'_i$ its ambient log gradient extended by zero in the odd slots. The cutoff derivative in this note always occurs in the chart collar. At time zero represent any dependence on the original log variables by $Z_0$ in a smooth ambient extension. The vertex frames and exterior data are held fixed. Denote the sum of left derivatives on all slots of a test $U$ at times strictly below $s$ by $\partial_{i,<s}U$. Use one derivative per time label, even when factors share that label. All polynomial factors can have smooth coefficients at time zero. They are taken at fixed times other than the moving time $s$.

Use $F^{\rm ex}$ for the joint untruncated interaction force at time zero and $A_s$ for the joint integrated covariance. Put
$$
 \begin{aligned}
  P_i(s,U)&=\mathbb J_\chi[F^{\rm ex}_i U-\partial_{i,<s}U]
                                     -\mathbb J[\chi'_i U],\\
  D_i(s,U)&=P_i(s,U)-\mathbb J_\chi[F_{s,i} U],
 \end{aligned}                                                        \tag{1}
$$
where $F_s$ is the [polynomial force](WILSON_JOINT_LOCAL_FLOW.md#2-bare-functions-and-finite-polynomials) through order $N$ in $g$, at zero mark parameter, evaluated at $Z_s$. Bare and running forces have no free quadratic part. For homogeneous $h_s$ at the moving time, with $\dot h_s$ denoting only its explicit coefficient derivative, we have
$$
 \boxed{\displaystyle
  \frac{d}{ds}\mathbb J_\chi[h_s U]
    =\mathbb J_\chi[(\dot h_s-L_{\dot A_s}h_s)U]
       +\sum_{ij}\dot A_s^{ij} P_j(s,(\partial_i h_s)U).}            \tag{2}
$$
Here the current factor $\partial_i h_s$ is **excluded** from $\partial_{j,<s}$. We require all columns used in integration by parts to be interior with full stencil margins. All identities are at a fixed finite volume of the chart, with finite numbers of times and degrees at each $B$. They are identities of integrals and can also be used on ordered time simplices.

For the proof, start with [the later-test proof](WILSON_JOINT_FUTURE_EQUATION.md#2-proof), including the single cutoff derivative. For each earlier real time $v<s$ the extra cross covariance derivative is $C_v\dot M_s$ and the mean integration by parts contributes $-\dot C_s M_v$. The sum is $-\dot C_s$, since $C_v\dot M_s=-\dot C_s(1-M_v)$ on the infinite lattice, also for $v=0$. The earlier odd cross covariance derivative is the negative odd block of $\dot A_s$, since the free pairing uses the later time. Current-later terms cancel exactly. The determinant and odd normalization cancel before the real differentiation as in the cited proof. In [the graded cross rule](WILSON_JOINT_LOCAL_FLOW.md#1-conventions) moving $F^{\rm ex}_j$ to the left of $\partial_i h_s$ removes its parity sign. The earlier derivative in (1) passing that same factor pays exactly the corresponding sign of the cross term, since $p_i=p_j$ when $\dot A_s^{ij}\ne0$. This proves (2). At a time label of $U$ the joint moments are continuous, by the free pairings and the Gaussian covariance. No derivative of the set of earlier labels occurs when integrating (2). A test whose own stencils are large may use a fixed extension by zero outside an interior region for its dependence on the smoothed fields. The formula only needs the indicated rows of the covariance acting on that test to agree with the interior stencils.

## 2. Linear transport on a path of fields

At each time set
$$
 b_s^j=\sum_i\dot A_s^{ji}F_{s,i},\quad
 (L_s)_k^j=\partial_k b_s^j,\quad
 (C_s')_k^j=\sum_i\dot A_s^{ij}\partial_i F_{s,k}
                  =(-1)^{p_j(1+p_k)}(L_s)_k^j .                     \tag{3}
$$
The last relation uses graded symmetry of the Hessian and graded symmetry of the covariance. Here $L_s$ is a matrix, distinct from the pairing operator $L_{\dot A_s}$. $C'_s$ denotes the displayed matrix only. A tangent has components on the **left** of $L_s$ and a covector components on the right. For example $(vL_s)^j=\sum_k v^k\partial_k b_s^j$.

Let $R_{s,k}=\dot F_{s,k}-L_{\dot A_s}F_{s,k}+{\cal D}_{\dot A_s}(F_{s,k},F_s)$ and $E_{0,k}=F^{\rm ex}_k-F_{0,k}$. For a fixed $U$, integrate (2) applied to $F_{s,k}$ from zero to $t$. The result is
$$
 \begin{aligned}
 D_k(t,U)={}&-\mathbb J_\chi[\partial_{k,<t}U]
      +\mathbb J_\chi[E_{0,k}U]-\mathbb J[\chi'_k U]
          -\int_0^t\mathbb J_\chi[R_{u,k}U]\,du\\
     &-\int_0^t\sum_j D_j(u,(C'_u)_k^j U)\,du .                      \tag{4}
 \end{aligned}
$$
The inserted matrix is at the current integration time, so (1) in the last integral differentiates only $U$ with the sign of passing the matrix. Formula (4) uses no estimate on the derivative of a conditional expectation or of the normalized ghost covariance.

Define $T_{v,t}$ by the ordered integrals
$$
        I+\sum_{l\ge1}(-1)^l
          \int_{v<u_1<\cdots<u_l<t} L_{u_l}\cdots L_{u_1}
                                      \,du_1\cdots du_l .             \tag{5}
$$
For now all products of running coefficients are expanded through **total** order $N$ in $g$, counting any fixed testing data as order zero. Each $L$ has positive order, so at most $N$ factors enter and all expressions are finite. The following is a rule for the main part of (4):
$$
 D_k(t,U)\ \leadsto\
       -\mathbb J_\chi[\mathfrak D_{t,k} U],\qquad
 \mathfrak D_{t,k} U=\sum_{v<t,j}(T_{v,t})_k^j \partial_{j,v} U .      \tag{6}
$$
The sum ranges over the labels of $U$ only. If $U$ is itself integrated over times, apply this first at fixed times. To verify the signs, upon passing another matrix $(C'_u)_k^j$ to the left of $(T_{v,u})_j^l\partial_{l,v}$ one pays $(-1)^{(p_j+p_k)(p_j+p_l+p_l)}$. This converts $C'$ into $L$ by (3) and gives exactly the product order in (5). The induction starts with the first term of (4).

Rule (6) is bookkeeping **inside the actual integrals**. For an exact statement add back the following terms with the signs given by (4). Keep every termination in $E_0,\chi'$ or $R$ at each visited node. Upon exceeding total order $N$ keep the unexpanded $D$ at that node by (1). This last term can contain one derivative of the original $U$, since the inserted $C'$ matrices are at that node's time or later. These prescriptions follow by finite iteration. There is no substitution of a coupling series for the underlying probability. The [estimates on the errors](WILSON_TRANSPORTED_ROTATION_BOUNDS.md) use the full values of the fields at their actual coupling.

## 3. Cancellation against a graded skew matrix

Use an ordinary smooth one-form $\alpha$ in the ambient logs at zero, extended by zero in odd slots. Define $W_{t,i}=(T_{0,t}\alpha)_i$. In total degrees at most $N$, for a numerical matrix $B$ vanishing between different parities and satisfying $B^{ik}=-(-1)^{p_i p_k}B^{ki}$, we have
$$
 \boxed{\displaystyle
 \sum_{ik} B^{ik}\mathfrak D_{t,k} W_{t,i}
    =\tfrac12\sum_{ikja} B^{ik}
        (T_{0,t})_k^j(T_{0,t})_i^a
                           (\partial_j\alpha_a-\partial_a\alpha_j).} \tag{7}
$$
On the right $j,a$ range over ordinary even links only and both derivatives use the original log coordinates. No second derivative of $\alpha$ is required.

Indeed the derivative at zero gives the right side before antisymmetrization. Both transported factors have parity of their first index for these even outputs, so switching $i,k$ and $j,a$ after contraction changes the sign. Every other derivative hits an occurrence of $L_u$ in (5). Splitting the two ordered integrals at $u$ gives the negative of the integral of
$$
 \sum_{ikjlq} B^{ik} (T_{u,t})_k^j
    (-1)^{p_j(p_i+p_l)} (T_{u,t})_i^l
                   (\partial_j\partial_l b_u^q)\,W_{u,q}.
$$
Upon exchanging $i,k$ and $j,l$, the product excluding $B$ transforms by $(-1)^{p_i p_k}$. In fact the exponent is
$$
    p_j(p_i+p_l)+p_l(p_k+p_j)+(p_k+p_j)(p_i+p_l)+p_jp_l
                         \equiv p_i p_k\pmod 2 .
$$
Thus this entire expression vanishes. The ordered intervals of the two upper transports are independent and of equal length. Exchange preserves the **total** order cutoff. Equations (6)–(7) let the leading pairing with a rotation depend only on the antisymmetrized first derivative, even when the one-form involves nearly all Wilson links.

