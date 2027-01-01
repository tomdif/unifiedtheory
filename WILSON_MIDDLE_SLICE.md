# The size of a spatial middle slice and a normalized two-tick test

25 December 2026 AST · Proof for review · [Route A, Mechanism Hunt 1C §3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1C_EXACT_INTEGRAL_POST_COULOMB_G1.md) · [Magnetic reflection](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection) · [Current lattice bound](WILSON_EXTERIOR_TRANSFER.md)

## 1. The difficulty with a raw row

Take a spatial $L^3$ torus, $L\ge5$, unit quaternion links, magnetic probability
$d\mu\propto\exp(b\sum_{p\ {\rm spatial}}\Re U_p)dU$, $0<b<\infty$.
Write $D$ for the normalized one-step electric convolution restricted to the invariant space in probability Haar. Use a real Haar-orthonormal spin basis $\Psi_k$ diagonalizing $D$, with
$$
        \Psi_0=1,\qquad d_k=\prod_e c_{k_e}(b)>0,\quad
           c_i(b)=I_{i+1}(b)/I_1(b),\qquad u=c_1(b).
$$
Multiplicity labels are included. Set $G_{kl}=\mathbb E_\mu\Psi_k\Psi_l$,
$m_k=\mathbb E_\mu\Psi_k$ and $G^\circ=G-mm^t$. The [two-tick middle formula](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1C_EXACT_INTEGRAL_POST_COULOMB_G1.md#3-exact-2-tick-double-slab-transfer-matrix-t2--a12k1-a-k1-a12-section-4-of-json) is correct with the physical gauge projection or the equivalent restriction. The middle kernel in its units is $D G D$.

However, for **every fixed $b>0$**, there are $c_b,C_b>0$ such that at a single elementary plaquette label $p$, for all large $L$,
$$
 \boxed{\begin{split}
         \sum_l d_l |G_{pl}|,\qquad
         \sum_l d_l |G^\circ_{pl}| &\ \ge\ c_b e^{C_b L^3}
                              \quad\text{each}.
 \end{split}}                                                       \tag{1}
$$
One can omit $l=0$. More generally both $D^{s/2}G D^{s/2}$ and $D^{s/2}G^\circ D^{s/2}$ have exponentially many eigenvalues of exponentially large size, for **any fixed $s>0$**, including $s=2$. This is in the units of the middle formula, with just the three-dimensional magnetic integral divided out. It concerns even the region of small $b$ where there are separate gap proofs.

Thus any use of such a row in a volume-independent bound needs additional normalization, a connected expansion with additional cancellations, or a computation on a single finite seed. The observation is compatible with a small *normalized* transfer spectrum above its ground state. A comparison which includes the full vacuum factor is not ruled out by (1).

## 2. A positive family of disjoint readings

Use the real fundamental character $\chi_p=2\Re U_p$. We use
$$
                       -2\le\chi_p\le 2,\qquad
                 \mathbb E_\mu\chi_p\ge 2u .                         \tag{2}
$$
For the latter, remove the interaction at $p$ and reflect across its middle perpendicular to one of its axes. In the removed law every character of $U_p$ has nonnegative expectation. This is the [single-face reflection calculation](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection). For odd lengths the opposite reflection plane is through sites, for even lengths the opposite crossing is a second matching of disjoint links. Set crossing links to identity by vertex gauges, at both matchings in the latter case. The crossing kernels on tangential links are positive definite by the positive character coefficients, including the inserted character at the removed face. Identical reflected halves give a nonnegative quadratic form. Restoring the face at variable strength $t$, divide its partition ratio by the Haar integral of $e^{t\Re U}$. The result is a sum with nonnegative coefficients of the nondecreasing $c_i(t)$, hence its logarithmic derivative is nonnegative. For completeness $I_{j+1}/I_j$ increases for integer $j\ge1$ since it is the derivative of $\log(t^{-j} I_j(t))$, whose derivative again is a variance under the tilted density proportional to $e^{tx}(1-x^2)^{j-1/2}$ on $[-1,1]$. Multiply these positive ratios. This proves (2).

Choose a family $\mathcal F$ of $N=\lfloor L/2\rfloor^2 L$ vertex-disjoint elementary squares, for instance in the first two axes with bases on their even pairs in each third layer. Include $p$ by a translation and choice of axes. For any subset $A$, $\Psi_A=\prod_{q\in A}\chi_q$ is the unique feature up to sign at those spin labels. Indeed on each simple cycle the degree-two invariant contraction is unique, and the components are vertex-disjoint. The features are orthonormal by product Haar and $d_A=u^{4|A|}$.

For $0<t\le u/4$ and any subfamily $F$ of size $n$ put
$$
           P_F=\prod_{q\in F}(1+t\chi_q),\qquad
     l(t)=\tfrac{1+u}2\log(1+2t)+\tfrac{1-u}2\log(1-2t).
$$
The chord between the two endpoints bounds each concave log from below. By (2) and Jensen,
$$
       \mathbb E_\mu P_F\ge e^{n l(t)},\qquad
       \mathbb E_\mu P_F^2\ge e^{2n l(t)},\qquad
                           l(t)\ge 2ut-4t^2\ge ut .                   \tag{3}
$$
The scalar estimate uses $\log(1+x)\ge x-x^2$ for $|x|\le1/2$ by differentiation. No independence under the magnetic law is assumed.

For (1) use $F=\mathcal F\setminus\{p\}$ and $t=\min(u^4,u/4)$. Set $m=\mathbb E_\mu\chi_p$. The conditional distribution of any one chosen link of $p$ given all the other links dominates $e^{-8b}$ times probability Haar. It sees four spatial plaquettes, each exponent between $-b$ and $b$. Consequently
$$
 \begin{split}
         \mathbb E_\mu[\chi_p^2 P_F]&\ge e^{-8b}\mathbb E_\mu P_F,\\
  \operatorname{Cov}_\mu(\chi_p,(\chi_p-m)P_F)
           &=\mathbb E_\mu[(\chi_p-m)^2 P_F]\ge e^{-8b}\mathbb E_\mu P_F .
 \end{split}                                                        \tag{4}
$$
In both cases probability Haar on that link gives mean zero and second moment one to the character. All expansion coefficients of $\chi_p P_F$ are bounded in absolute value by $u^{-4} d_A$ at their respective labels. For $(\chi_p-m)P_F$ use $\max(2,u^{-4})d_A$, and its constant term is immaterial to covariance. This proves (1), including an explicit lower bound $e^{-8b+(N-1)ut}/\max(2,u^{-4})$ on each of the two sums over nonempty labels.


## 3. The same growth after any fixed number of electric factors

Split $\mathcal F$ into $F$ of size $n$ and $J$ of size $r=N-n$. Take
$$
           f=P_F\sum_{\emptyset\ne B\subset J} a_B\Psi_B .
$$
Condition on all links except one on each square in $J$. The joint conditional density dominates $e^{-8br}$ times the corresponding product Haar, by counting the union of all touched faces. Under that product the $\Psi_B$ are orthonormal with mean zero. For any scalar $c$ this gives
$$
           \mathbb E_\mu(f-c)^2\ge
                 e^{-8br+2n l(t)}\sum_B a_B^2 .
$$
For a function with Haar coefficients $\widehat f_A$, its vector in the quadratic form of $D^{s/2}G^\circ D^{s/2}$ has coordinates $d_A^{-s/2}\widehat f_A$. The squared norm of this vector is
$$
       (1+t^2/u^{4s})^n\sum_{\emptyset\ne B\subset J} a_B^2 u^{-4s|B|}.
$$
Take $t=\min(u/4,u^{4s+1})$. By (3), $2 l(t)-\log(1+t^2/u^{4s})\ge ut$. Hence on this entire space of dimension $2^r-1$ the Rayleigh quotient is at least
$$
                    \exp\{n u t-r(8b+4s|\log u|)\}.                 \tag{5}
$$
Choose $r=\lfloor \delta N\rfloor$ with fixed $0<\delta<ut/(ut+8b+4s|\log u|)$. The exponent is bounded below by a positive multiple of $N$ for large $L$. Taking the best $c$ proves the assertion for the centered matrix, and setting $c=0$ proves it for the raw one. The usual compact min-max principle applies, since the magnetic density is bounded at each fixed volume and all positive powers of $D$ are trace class by the single-link factorial tails. In particular subtracting a bounded number of modes from an unnormalized middle calculation would still leave the obstruction.

## 4. A normalized replacement on a finite seed

There is a different way to exploit the middle formula. Work on one finite spatial grid with the same conventions. Set
$$
                     H=D^{1/2}G D^{1/2}.
$$
Its nonzero spectrum equals that of the Wilson transfer in normalized magnetic units by the equality of the nonzero spectra of $B^*B$ and $BB^*$, with $B$ magnetic square root times the square root of the electric convolution. Let $\Lambda$ be the leading eigenvalue of $H$ and $U(t)=\sum_{i>0}(\lambda_i/\Lambda)^t$.

Take the open magnetic law on $m$ spatial slices with electric kernel $D$ in each of its $m-1$ connecting steps, full magnetic weight on each slice, and free ends. Use normalized magnetic probabilities and write $Z_m=\langle e_0,H^m e_0\rangle$ for its integral. A real-valued spin basis suffices by realness of the kernels. Define
$$
 \begin{split}
   (s_m)_k&=\sqrt{d_k}\,\mathbb E_m\Psi_k(X_1),\\
   (C_m)_{kl}&=\sqrt{d_kd_l}\,
          \operatorname{Cov}_m(\Psi_k(X_1),\Psi_l(X_m)),\\
   t_m&=s_m^t s_m=Z_{2m}/Z_m^2,\qquad
   P_m=I-s_m s_m^t/t_m .
 \end{split}
$$
The open means at either end agree by reversal. Direct insertion at the ends gives
$$
        H^m/Z_m=s_m s_m^t+C_m,\quad C_m e_0=0,\quad C_m\succeq0 .
$$
The last assertion is the Schur complement of entry $00$, which is 1. In particular the scalar coefficients of the **centered** matrix for $m=2$ use the covariance under the joint law of adjacent slices with density proportional to $D(x,y)$ in $d\mu(x)d\mu(y)$. They do not use the uncentered one-slice $G$ alone.

The exact doubling identities and a sufficient bound are
$$
 \boxed{\begin{split}
       Z_{2m}&=Z_m^2 t_m,\qquad
       s_{2m}=s_m+C_m s_m/t_m,\qquad
       C_{2m}=C_m P_m C_m/t_m,\\
       U(2m)&\le\|C_m\|_{\rm HS}^2/t_m^2 .
 \end{split}}                                                       \tag{6}
$$
Square the preceding rank-one decomposition and take column zero to get the first two identities. Subtract the new rank-one part to get the third. For the inequality, positive rank-one interlacing bounds the excited eigenvalues of $H^m/Z_m$ by the successive eigenvalues of $C_m$, starting at its largest. Also $\Lambda^m/Z_m\ge t_m$ by testing in the direction of $s_m$. One may strengthen the denominator to $(Z_{3m}/(Z_{2m} Z_m))^2$, the squared Rayleigh quotient on the same vector. The simpler denominator already retains a common vacuum normalization on both sides.

At $m=2$ this gives a concrete target on $5^3$,
$$
 \boxed{\displaystyle
 \frac{\sum_{k,l} d_k d_l
    |\operatorname{Cov}_2(\Psi_k(X_1),\Psi_l(X_2))|^2}
       {\left(\sum_k d_k |\mathbb E_2\Psi_k(X_1)|^2\right)^2}
         \ \le\ 0.00267929 .}                                        \tag{7}
$$
At any particular bare coupling, (7) would give the [same period propagation](WILSON_SHARED_TRANSFER.md#6-summation-propagation-and-checks) and gap $\ge0.15522095$ on all spatial rectangles with sides at least five. Alternatively measure the left side using just partitions,
$$
      \frac{Z_2^2\,\operatorname{Tr} H^4}{Z_4^2}
                   -\frac{2 Z_2 Z_6}{Z_4^2}+1.                      \tag{8}
$$
Indeed $\|C_m\|_{\rm HS}^2=\operatorname{Tr}H^{2m}/Z_m^2-
2 Z_{3m}/Z_m^3+t_m^2$. For $m=2$ the first two terms of (8) are close in a narrow spectrum, so a direct numerical subtraction needs certified correlated errors. The target remains to be estimated at $b=1.05$ or larger. The coefficient $u^2$ of a single doubled electric edge alone does not control (7).

