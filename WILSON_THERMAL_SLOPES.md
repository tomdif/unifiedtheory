# Excited-state slopes and an open Wilson coupling interval

26 December 2026 (New York) · Proof for review · [Interval arithmetic](scripts/wilson_thermal_slopes.py) · [Data](data/wilson_thermal_slopes.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonThermalSlopes.lean)

## 1. A consequence of the six-cube calculation

Let $U=U_b(4;6^3)=\operatorname{Tr} H_b^4-1$ in the ordinary periodic four-dimensional $SU(2)$ Wilson theory with plaquette exponent $b\,\tau(U_p)$, $\tau=\operatorname{Tr}/2$. Here $H_b$ is the positive transfer, including the gauge projection, divided by its Perron eigenvalue. There are $L=648$ spatial links, also $L$ spatial faces. We prove the two-sided bound
$$
 \boxed{-0.58 L\le\frac{1}{4}\frac{d}{db}\log U
                   \le 0.71 L
      \qquad(1.019\le b\le1.021,\quad .009\le U\le.01030).}            \tag{1}
$$
The factor $U$ in the bound for $U'$ matters at a small trace. The proof uses the electric harmonic distribution of each eigenstate, a magnetic moment comparison, reflection in a deleted plaquette and a spin integral. No sign of the derivative of the gap is assumed.

Thus the [parallel contact calculation](WILSON_PARALLEL_CONTACTS.md#8-the-fourth-moment-and-propagation) at $b_*=1.020$ with $U_{b_*}<.01020$ gives
$$
 \begin{array}{c}
  1.0199936\ \le b\le\ 1.0200052\\[2pt]
  \Downarrow\\
  U_b(4;6^3)<.01030,\qquad
  \gamma_b(\mathbf M)\ge.0102\quad(M_i\ge6).
 \end{array}                                                       \tag{2}
$$
Indeed use a last crossing of $.01020$ before a first hitting of $.01030$ in the direction being tested. On that segment the increase in $\log U$ would be at most $4L\cdot.58\cdot.0000064$ going left or $4L\cdot.71\cdot.0000052$ going right. Both are strictly below $\log(103/102)$. Continuity also covers a starting value below $.009$. Use [the period comparison](WILSON_TWO_CUT_REFERENCE.md#2-periods-between-multiples-of-the-stride) with stride one. The [thermodynamic argument](WILSON_INFINITE_TRANSFER.md) applies to every periodic limit along even cubes on this interval, including the nontrivial positive spectrum statement with the variance bound evaluated at the actual $b$.

At the center the original lower bound $.0267$ is stronger. This is a local result at one lattice spacing. The volume factor in (1) prevents its use as a uniform differential bound along a refining sequence.

## 2. A vacuum pressure estimate with a deleted face

Use spatial coefficient $a$ and temporal coefficient $b$. Write
$$
 Z(t)=\int e^{t\tau(u)}du=2I_1(t)/t,\qquad
 c_j(t)=I_{j+1}(t)/I_1(t),\qquad r_j(t)=I_{j+1}(t)/I_j(t).
$$
Here $Z$ is a **single-link** integral with probability Haar measure. Let $S$ be the sum of the spatial plaquette traces $\tau$. Use the transfer
$$
 T_{a,b}=M_a K_b P M_a,\qquad
 M_a=e^{aS/2},\qquad K_b=\bigotimes_e k_b,\qquad
 k_b(u)=e^{b\tau(u)}/Z(b)
$$
where a density in the tensor product means convolution. $P$ is spatial gauge projection. Write $\ell(a,b)$ for the top eigenvalue. Removing $P$ does not change it by [positivity and gauge symmetry](WILSON_INFINITE_TRANSFER.md#2-transfers-with-and-without-gauge-projection). The raw log pressure per time step is
$$
                    p(a,b)=\log\ell(a,b)+L\log Z(b).
$$
We will use
$$
       \partial_a p\ge Lr_1(a),\qquad\partial_b p\ge Lr_1(b),
       \qquad \log\ell(a,b)\ge L\log Z(a).                            \tag{3}
$$

To prove this, first take even temporal length at least four. Erase the weight of one face, and reflect in the plane cutting it through the midpoints of two opposite links, with the second reflecting plane half a period away. All periods are even and at least four. The crossing links of the two planes form disjoint pairs of endpoints. For gauge-invariant integrands fix these links to one by a change of variables on the other links, integrating their Haar measures to one. Each remaining crossing face then has weight $e^{t\tau(u v^{-1})}$ between mirror links $u,v$, a positive semidefinite kernel by character expansion. All weights off the two planes are products of mirror halves. The erased face can be replaced by any character $\chi_j(u v^{-1})$, also positive semidefinite. The resulting integral is nonnegative by expansion as a sum of squares. This proves that in the deleted law all character means of that plaquette are nonnegative.

Restoring its coefficient $t$ multiplies the deleted partition by
$$
  Z(t)\left[1+\sum_{j\ge1}(j+1)c_j(t)\,\mathbb E_{\rm del}\chi_j(U_p)\right].
$$
The bracket is increasing because $c_j=\prod_{i=1}^j r_i$, and $r_i$ is the mean of $x$ under the tilted weight $e^{tx}(1-x^2)^{i-1/2}$ on $[-1,1]$. Differentiation gives a variance. The mean of $\tau(U_p)$ after restoration is thus at least $r_1(t)$. This is a one-face argument with **all other coefficients fixed at their reflection-symmetric values**.

Sum over faces of one type, divide by the time length and take that length to infinity. For example, integrate each bound between two coefficients before passing to the limit and then differentiate the differentiable pressure. The limit and differentiability follow from strict positivity of the kernel, compactness and simplicity of the top eigenvalue. The operator family is analytic in Hilbert–Schmidt norm near each positive pair by its bounded kernels on compact sets. This proves the derivative statements in (3). As $\ell(0,b)=1$, integration gives the last statement.

## 3. Four links give upper bounds on the same pressure

Delete a face as before and condition on all other links except its four boundary links. Each such link has density proportional to $e^{h_i\tau(u_i v_i^{-1})}$, with $v_i$ fixed and $h_i$ at most the sum of its five other face coefficients. No other face contains two of these links. Thus in the deleted law they are conditionally independent. Their product along the face, with the necessary inversions, has degree-$j$ matrix expectation equal to $\prod_i c_j(h_i)$ times a unitary matrix. Its character expectation lies between $\pm(j+1)\prod_i c_j(h_i)$.

For an upper bound $A$ on the face coefficient, $H_*$ on all four fields, set
$$
 B_j=(j+1)^2 c_j(A)c_j(H_*)^4,\qquad
 s_j=j/A+r_{j+1}(A).
$$
If $m$ satisfies
$$
 \frac{\sum_{j\ge0} B_j s_j}{\sum_{j\ge0} B_j}\le m,\qquad
             m\le\min(1/A+r_2(A),\,2/A),                             \tag{4}
$$
then the **restored** conditional mean of $\tau(U_p)$ is at most $m$. Indeed we can first raise the target coefficient to $A$ by the variance identity. In the character expansion of $e^{A\tau}(\tau-m)$ the coefficient of $\chi_j$ is $Z(A)(j+1)c_j(A)(s_j-m)$ by Bessel differentiation. All coefficients with $j\ge1$ are nonnegative by the second condition. Bound their conditional expectations by the aligned maximum above and keep the constant term exactly. The first condition makes the sum nonpositive. This proof uses no independence of the four fields.

Hereafter take $1.019\le b\le b_+=1.021$ and start at $a=b$. At this point both types of face have the upper bound from $(A,H_*)=(b_+,5b_+)$. When increasing $a$ by $x$ only, a spatial link on the target has three other spatial faces and two temporal ones. We can use $(b_++x,5b_++3x)$. Equation (4) gives, with $h=3/5$,
$$
 \begin{aligned}
 (\partial_a p+\partial_b p)(b,b)&\le2\cdot.454 L,\\
 \log\ell(b+h,b)-\log\ell(b,b)&\le.534 h L,\\
 \log\ell(2b,b)-\log\ell(b,b)&\le.576 b L.                            \tag{5}
 \end{aligned}
$$
The averages used here are bounded respectively by $.453249816,.531780904,.573399060$. For the last two bounds divide the increment into 32 equal intervals. Evaluate the common upper bound using the right endpoint in both $A$ and $H_*$. In the last calculation use $b_+$ for the length when generating the **bounds** on those arguments. The length multiplying the average remains $b$. The verifier uses degrees $j<48$ in the denominator and additionally allows $3\cdot49^3(A/4)^{48}$ for the omitted numerator. This follows from $r_i(A)\le A/(2(i+1))$, $s_j\le j+1$ for $A\ge1$, and successive majorant ratios below $2/3$. It checks the second condition in (4) for every bound.

## 4. Bounding the average energy charged by a fourth moment

Write $\ell=\ell(b,b)$, let $\ell_i>0$ run through the positive eigenvalues of $T=T_{b,b}$ with multiplicities and unit eigenvectors $\psi_i$, and put $E_i=\log(\ell/\ell_i)$, $R_i=e^{-E_i}$. Index zero denotes the vacuum. On the excited spectrum average with weights $R_i^4/U$, denoting this average by a bar. Jensen gives
$$
       \overline E\le\frac13\log\frac{\operatorname{Tr} H_b}{U}
$$
by applying it to $e^{3E_i}$. We show
$$
   \log\operatorname{Tr} H_b\le.108 L,\qquad
                  \overline E\le.039 L\quad\text{if }U\ge.009.        \tag{6}
$$

First $K_b P$ dominates the projection onto constants in positive operator order. Hence $\ell\ge\int M_b^2$. The trace from the diagonal kernel is therefore bounded by the maximum diagonal of $K_bP$. At a fixed link configuration this diagonal is the spin integral
$$
        Z(b)^{-L}\int
          \exp\big(b\sum_{xy} g_x^\top O_{xy}g_y\big)
              \prod_x d\sigma(g_x).
$$
The sum is over spatial edges once, $g_x$ are unit quaternions with uniform law on $S^3$, and $O_{xy}$ are orthogonal matrices from conjugation by the fixed link. The diagonal formula follows directly by integrating the site gauge variables. Alternatively the trace formula follows from the absolutely convergent harmonic expansion, since the single-link coefficients decay factorially.

Expand the exponential in edge powers. At a vertex of degree $2k$ the spherical tensor is the sum of all pairings divided by $4\cdot6\cdots(2k+2)$, as follows by decomposing a standard Gaussian into radius and direction. Odd tensors vanish. Each resulting closed index loop contributes the trace of a product of orthogonal matrices, possibly transposed. Its magnitude is at most four, the value with identity matrices. For $w=6.166$ the spherical pairing coefficient is at most
$$
     \frac{w^2}{24}\,w^{-k}
$$
since $w^k/(4\cdot6\cdots(2k+2))$ peaks at $k=2$. Replace every vertex by an independent centered four-dimensional Gaussian with covariance $I/w$, paying $w^2/24$ per site. This bounds the expansion by the untwisted Gaussian one with nonnegative pairing sums. Absolute convergence also follows by $w>6b$ and the bound $\sum_{xy}|g_x||g_y|\le3\sum_x|g_x|^2$. Writing $A_{\rm sp}$ for the adjacency of the six-cube,
$$
 \operatorname{Tr} H_b\le
 \frac{(w^2/24)^{216}}{Z(b)^{648}}\,
                   \det(I-b A_{\rm sp}/w)^{-2}.                       \tag{7}
$$
Its adjacency spectrum consists of all sums of three choices from $(2,1,-1,-2,-1,1)$ with multiplicities. Pair opposite eigenvalues to see that the inverse determinant increases with $b$. Using $1.021$ there and $1.019$ in $Z$ gives at most $.107488703$ for the log of (7) divided by $L$. Since $\log(1/.009)<5$, this proves (6).

## 5. Scores in the individual states

Define the diagonal score $m_i=\langle\psi_i,(dT/db)\psi_i\rangle/\ell_i$ with the isotropic derivative. Put $M=M_b$ and denote by $P_{\mathbf j}$ the orthogonal projection onto electric degrees $\mathbf j=(j_e)$, commuting with $P$. Then
$$
 \begin{aligned}
 d_{\mathbf j}&=\prod_e c_{j_e}(b),&
 \nu_i(\mathbf j)&=d_{\mathbf j}\|P_{\mathbf j} P M\psi_i\|^2/\ell_i,\\
 m_i&=\langle S\rangle_i+
               \mathbb E_{\nu_i}\frac{d}{db}\log d_{\mathbf j},&
 \langle f\rangle_i&=\langle\psi_i,f\psi_i\rangle.                    \tag{8}
 \end{aligned}
$$
Indeed $\nu_i$ has mass one by the transfer quadratic form. Differentiating the two outer multipliers gives the magnetic expectation, using the eigenvalue equation on the respective sides. The harmonic series for the kernel and its derivative are absolutely convergent at positive $b$ on compact coefficient intervals.

For $x\in\mathbb R$ we have the moment comparison
$$
       \langle e^{xS}\rangle_i\le\ell(b+x,b)/\ell_i .                  \tag{9}
$$
In fact $T\ge\ell_i|\psi_i\rangle\langle\psi_i|$ as positive operators. Multiply on both sides by $e^{xS/2}$ and take norms. At $x=-b$ or $h=.6$, Jensen, (3) and (5) give
$$
  \frac{L\log Z(b)-E_i}{b}\le\langle S\rangle_i
                 \le .534 L+ E_i/h.                                  \tag{10}
$$

A second use of (9) at $x=b$ controls the **electric** distribution. By Jensen,
$$
 \begin{aligned}
 \mathbb E_{\nu_i}[-\log d_{\mathbf j}]
 &\le\log\mathbb E_{\nu_i}d_{\mathbf j}^{-1}
   =\log(\|P M\psi_i\|^2/\ell_i)\\
 &\le\log\ell(2b,b)-2\log\ell_i\\
 &\le .576 b L-L\log Z(b)+2E_i.                                       \tag{11}
 \end{aligned}
$$
For every degree the squared-amplitude distribution in (8) thus controls a logarithmic harmonic cost. In our interval,
$$
           0\le (\log c_j)'\le .643(-\log c_j).                       \tag{12}
$$
The lower bound follows from the tilted means. At $j=1$, divide $1/b+r_2(b)-r_1(b)$ by $-\log r_1(b)$ and take monotone endpoints for each term. For $j\ge2$ the numerator $j/b+r_{j+1}-r_1$ is at most $j/b$ since $r_{j+1}\le b/8<r_1$. Also $-\log c_j\ge j\log(4/b)+(j-1)\log(3/2)$ by the Bessel recurrence. The two ratio bounds are $.642112096$ and $.625766165$ respectively. For $j=0$ both sides vanish.

The vacuum score is the derivative of $\log\ell(b,b)$ and satisfies
$$
       r_1(b)L\le m_0\le (2\cdot.454-r_1(b))L
$$
by (3) and (5). Combine (6), (8) and (10)–(12) with $r_1(b)>.244$ and $\log Z(b)>.127$ to obtain
$$
 \begin{aligned}
 (\overline m-m_0)/L
     &\le.534+.039/.6+.643(.576\cdot1.021-.127+2\cdot.039)-.244<.71,\\
 (m_0-\overline m)/L
     &\le2\cdot.454-.244-(.127-.039)/1.021<.58 .
 \end{aligned}
$$
Finally $U'=4\sum_{i\ge1} R_i^4(m_i-m_0)$ by differentiating the trace of the fourth power and using cyclicity. The products are trace class by Hilbert–Schmidt regularity. This argument needs only the derivative of the simple top eigenvalue and allows degeneracies among all other levels. It proves (1).

## 6. Substitution of stronger inputs

The proof above uses only one number from the contact expansion. These are checked radii around $1.020$ sufficient to keep the same $.01030$ ceiling. The first row is used in (2). The remaining rows are **implications** if the respective center bounds are supplied, for comparison with [Gemini Route A, Hunt 1K](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1K_PURE_WILSON_1020_CLOSURE.md). The final row rounds the reported fourth power $.30999^4$ upward.

| Upper bound at the center | Distance to the left | Distance to the right |
|---:|---:|---:|
| .010200 | .0000064 | .0000052 |
| .010161 | .0000089 | .0000072 |
| .009492 | .0000540 | .0000440 |
| .009366 | .0000620 | .0000510 |
| .009235 | .0000720 | .0000590 |

~~~sh
python3 -B scripts/wilson_thermal_slopes.py
~~~

The verifier recomputes the spin determinant, Bessel bounds, conditional face sums, pressures, slope constants and interval tests at 160 and 256 bits. The Lean comparisons cover some of the algebraic steps. The operator, reflection, Gaussian, character and differentiation arguments are mathematical inputs.

