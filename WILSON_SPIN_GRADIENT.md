# A gap for the spatial SU(2) lattice Hamiltonian by fusion at a shared link

24 December 2026 AST · Proof for review · [Earlier chart bound](WILSON_EXCITATION_FLOW.md#7-continuous-time-with-the-spatial-lattice-retained) · [Rational checks](scripts/wilson_spin_gradient.py) · [Recorded values](data/wilson_spin_gradient.json) · [Scalar Lean checks](UnifiedTheory/Audit/WilsonSpinGradient.lean)

## 1. Claim and normalizations

Use a three-dimensional periodic **cube** of any side $L\ge6$, with one $SU(2)$ matrix per positive link, product probability Haar measure and the full gauge-invariant Hilbert space. Identify $SU(2)$ with the unit three-sphere. Write
$$
 H=H_0-dV,\quad H_0=-\tfrac12\sum_e\Delta_e,\quad
 V=\sum_p X_p,\quad X_p=\tfrac12\operatorname{Tr}U_p .
$$
Each elementary spatial square is counted once. There are $M=3L^3$ links and also $M$ squares. For real $d$, denote the gap above the ground energy by $g$. With complex $d$, the statement is that there is an algebraically simple eigenvalue $E_*$ and all other eigenvalues have real parts at least $\Re E_*+g$.

For $|d|\le0.404$ put
$$
 F=4|d|,\qquad a=161/208,\qquad b=145/1664,\qquad
 D=9-6F+(1-a)F^2+bF^3/3 .
$$
Then
$$
 \boxed{\displaystyle g\ \ge\ \min\big\{3\sqrt D,\ 2\sqrt D+2(1-a)F\big\}.}       \tag{1}
$$
For bounds on a whole disk one can evaluate the right side at its radius, as explained below.

| Upper bound on $\lvert d\rvert$ | Strict lower bound on $g$ |
|---:|---:|
| $0.100$ | $5.333$ |
| $0.300$ | $3.492$ |
| $0.375$ | $2.235$ |
| $0.400$ | $0.936$ |
| $0.404$ | $0.387$ |

At $d=0$ the gap is exactly six. The result is in continuous time at fixed **spatial** cutoff. It supplies neither weak-coupling bounds nor a continuum construction.

The method writes the leading vector as an ordinary pointwise exponential $e^f$. This is the coupled-cluster form used in [Hamiltonian lattice gauge calculations](https://arxiv.org/abs/hep-lat/9805011). We use an infinite series with norm control. The essential estimates are a dimension-weighted mean of the absolute derivative in the fusion channels and a further saving on three consecutive common links.

## 2. A norm on spin networks

Label a link by the nonnegative integer $n$ for spin $n/2$. Its dimension is $n+1$, and its eigenvalue for $-\Delta$ is $C_n=n(n+2)$. Write $\mathbf n$ for a labeling and $C(\mathbf n)=\sum_e C_{n_e}$. For one labeling the coefficient space of invariant functions is the tensor product over vertices of the spaces of invariant tensors in the incident representation factors, taking duals according to edge orientation. This is the [fixed-graph spin network decomposition](https://arxiv.org/abs/gr-qc/9411007). Equivalently apply Peter–Weyl on the links and Haar projection separately at each vertex.

Use the **unscaled** representation matrices in each contraction. Give the coefficient tensor the projective norm $A_{\mathbf n}$, the infimum over finite sums of simple tensors of the sum of the products of their vertex Hilbert norms. Sum over $\mathbf n$ for the norm $A$. For example at bivalent vertices the normalized invariant joining two copies of a label $n$ is a unitary identification divided by $\sqrt{n+1}$. Thus a character around a square has norm $(n+1)^2$, and $\|X_p\|_A=2$. The $L^2$ norm at a fixed labeling is the Hilbert tensor norm of the coefficients divided by $\sqrt{\prod_e(n_e+1)}$.

Two contraction bounds will be useful.

* The supremum of the function is at most its $A$ norm. Absorb the unitary matrix of each edge into one endpoint. In the absolute contraction each summation variable now occurs in just two vertex factors. Sum it by Cauchy–Schwarz, replacing those factors by their partial Euclidean norms, and repeat. The result is the product of the vertex norms.
* Pointwise multiplication is submultiplicative in $A$. On each edge decompose the tensor product of labels $n,m$ into $\ell=|n-m|, |n-m|+2,\ldots,n+m$ by orthonormal Clebsch–Gordan maps, using the dual map at the other end. Start with unit simple vertex tensors. At a vertex $v$ let $P_v(\boldsymbol\ell_v)$ be the squared norm after projecting the tensor product onto the specified incident labels. These numbers sum to one. The output at a global labeling costs at most $\prod_v\sqrt{P_v(\boldsymbol\ell_v)}$. The same repeated Cauchy–Schwarz, this time on the output labels, bounds their sum by one. Extend by the projective infimum and summation. This argument does not require the torus to be bipartite.

At a single marked edge the marginal of $P_v$ at either endpoint is
$$
                       p_\ell=\frac{\ell+1}{(n+1)(m+1)}.               \tag{2}
$$
Indeed each input invariant tensor has reduced state scalar on a single irreducible leg, by Schur's lemma. Their product has maximally mixed reduced state and the projection has rank $\ell+1$. Holding $\ell$ fixed, summing the other labels by Cauchy–Schwarz therefore costs at most $p_\ell$, from the two factors $\sqrt{p_\ell}$. The two endpoints are distinct.

## 3. A derivative bound uniform in both spins

Write $\Gamma_e(f,h)=\nabla_e f\cdot\nabla_e h$ bilinearly, and $\Gamma=\sum_e\Gamma_e$. By the product rule for the Laplacian the coefficient of the product in channel $\ell$ is multiplied by
$$
             t_\ell=\tfrac12(C_n+C_m-C_\ell).
$$
Put
$$
               w_n=\frac{2C_n}{n+1},\qquad W(\mathbf n)=\sum_e w_{n_e}.
$$
Then $w_n\le C_n$ and
$$
                     \sum_\ell p_\ell |t_\ell|\le w_nw_m/6.            \tag{3}
$$
If an input is zero the derivative vanishes. For $n=1$ and $m\ge1$, the two multipliers are $m+2,-m$ with probabilities $m/(2m+2),(m+2)/(2m+2)$. Both absolute contributions are $w_m/4$, giving equality. For $n,m\ge2$ we have
$$
        \sum_\ell p_\ell t_\ell^2=C_n C_m/3,\qquad
        w_n^2\ge32 C_n/9 .
$$
For the moment identity take the normalized trace of the square of the cross term in the tensor product Casimir, divided by four. In an orthonormal basis of the three generators the normalized traces of two skew generators in the same factor are $-C_n\delta_{ij}/3$ by rotational invariance and the Casimir identity. The second inequality follows from $(n+1)^2\ge9$. Cauchy–Schwarz and $(32/9)^2>12$ give (3).

For a function $f$ write $s_e(f)=\sum_{\mathbf n}w_{n_e}\|f_{\mathbf n}\|_{A_{\mathbf n}}$ and $\|f\|_W=\sum_e s_e(f)$. Work modulo constants using the zero Haar mean representative and let $Q$ remove constants. Define
$$
      S(f)=M^{-1}\|f\|_W,\qquad
      B(f,h)=\tfrac12 H_0^{-1}Q\Gamma(f,h).
$$
The inverse is on nonconstant functions. Its combination with $1/2$ multiplies an output norm by $W(\boldsymbol\ell)/C(\boldsymbol\ell)\le1$ when passing from $A$ to $W$. Thus
$$
 \|\Gamma(f,h)\|_A\le\tfrac16\sum_e s_e(f)s_e(h),\qquad
 \|B(f,h)\|_W\le\tfrac16\sum_e s_e(f)s_e(h).                         \tag{4}
$$
For $f$ invariant under translations and cubic rotations, $s_e(f)=S(f)$ for all $e$. Reversing an oriented link exchanges it with its dual representation and preserves these norms. We need cubic symmetry for the leading vector only. In particular $S(B(f,h))\le S(f)S(h)/6$ with this symmetry of $f$.

All these inequalities first hold on finite sums. The weighted spaces are complete by their construction from finite dimensional spaces and summable sequences. Absolute convergence in $W$ modulo constants implies convergence of the functions and their first derivatives uniformly at fixed volume. A single derivative on label $n$ costs at most $\sqrt{C_n}\le w_n$ in a unit direction, using the operator norm of a generator in the matrix contraction. The extension of $\Gamma$ is therefore the ordinary gradient product.

## 4. The first two orders and a three-link saving

Let $f_1=d H_0^{-1}V=dV/6$ and $f_2=B(f_1,f_1)$. At each link four squares contribute $3\cdot2|d|/6$ each, giving $S(f_1)=F$. Relative to the bound $F^2/6$ for $S(f_2)$ in (4), we can use the following component bounds, keeping their individual origins even when the same output labeling occurs more than once.

| Type | Fraction of $F^2/6$ | Output |
|---|---:|---|
| Distinct, $\ell=0$ at the common link | $3/8$ | six labels 1 |
| Distinct, $\ell=2$ at the common link | $35/104$ | six labels 1 and one label 2 |
| Same square after deleting the constant | $1/16$ | four labels 2 |

To check this table, distinguish one of the two squares at a marked link. The other is different three quarters of the time, in which case only this one link is common. By (2)–(3) the absolute costs of the two channels are equal. Their output factors $W/C$ are $1$ and $(18+16/3)/26=35/39$. In the remaining quarter use $\Gamma_e(X_p,X_p)=1-X_p^2$ for $e\in p$. Since $X_p^2=(1+\chi_2(U_p))/4$ where $\chi_2$ is the dimension-three character, removing the constant costs $9/4$ in $A$ against $2\cdot2\cdot(3/2)=6$ in (3). Multiplying by $W/C=2/3$ gives $1/4$ of that bound. This proves
$$
  S(f_2)\le aF^2/6,\qquad a=3/8+35/104+1/16=161/208 .               \tag{5}
$$
The same calculation with a general linear combination $k$ of the fundamental squares on one side gives
$$
                   \|B(f_1,k)\|_W\le a F\|k\|_W/6 .               \tag{6}
$$
Indeed at each link of each square in $k$ the four partners in $f_1$ still have equal weights.

Now consider $B(f_1,f_2)$. The following feature is specific to a path of common links. Suppose one square in $f_1$ and an input in the table share three consecutive links with constant label $m$ on the table side. Suppose also that the two internal vertices are bivalent in both inputs. The output label along that path must be a single $\ell$ by invariance at the two internal vertices. Fix this $\ell$. At each internal vertex the joint probability of the two incident labels is $p_\ell$ since they agree and have marginal (2). At the two distinct ends the same marginal bound applies separately. Sum the remaining labels by Cauchy–Schwarz as in §2. The product of the four square roots now gives $p_\ell^2$, even if the ends share another edge. For a derivative marked at any of the three links the price is reduced by half since
$$
             \sum_\ell p_\ell^2|t_\ell|
                     =\tfrac12\sum_\ell p_\ell|t_\ell|               \tag{7}
$$
for labels $1,m$. This follows from the equal absolute contributions in §3.

Each of the six outside links for a distinct pair lies on one of the two three-link paths remaining from the original squares. The internal vertices are bivalent because the two squares sharing the common edge have no additional common vertices. This holds also when the common label is two. On the same-square row every link lies on such a path with $m=2$. Fix one of these links as the derivative mark. Of the four possible partners from $f_1$, at least the original square contains the path. The fraction of the original $F^2/6$ bound assigned to eligible links, using the **upper** row weights in (5), is
$$
       \tfrac38+\tfrac{35}{104}\cdot\frac{18}{18+16/3}
                       +\tfrac1{16}=\frac{145}{208}.
$$
To see how to use upper bounds here, price each row by the weighted sum over its marked links after discounting one partner out of four on the eligible links. The proportions of weights within that row are fixed by its labels. Only then insert the row upper bound. Thus
$$
           S(B(f_1,f_2))\le (a-b)F^3/36,\qquad
                      b=(145/208)\cdot(1/4)\cdot(1/2).               \tag{8}
$$
The remaining terms need no special geometry.

## 5. Solving for the leading vector

Writing the eigenfunction as $e^f$ and removing constants gives
$$
             f=f_1+B(f,f),\qquad
             H_0 f=dV+\tfrac12 Q\Gamma(f,f).                         \tag{9}
$$
We solve the first equation in the complete zero-mean $W$ space restricted to invariant functions with the spatial symmetries. Let $y=aF^2/6$ and $s=3-\sqrt D$. On $0\le F\le202/125$ the discriminant is positive and $F+y\le s<3$. Indeed $D$ decreases there, $D(202/125)=4062829/243750000$, $F+y<3$, and $(3-F-y)^2-D=(a-b)F^3/3+a^2F^4/36\ge0$.

For $f=f_1+f_2+h$ with $S(h)\le t=s-F-y$, the map on the right of (9) minus $f_1+f_2$ has norm $S$ bounded by
$$
 \frac{2F(a-b)F^2/6+2Ft+(y+t)^2}{6}
              =\frac{s^2-(1-a)F^2-bF^3/3}{6}-y=t.
$$
Here (8) prices the two mixed terms $f_1,f_2$. The last equality is the quadratic equation for $s$. The Lipschitz factor on the ball is at most $2s/6<1$ by (4), proving (9) with $S(f-f_1)\le s-F$. This construction works for the whole closed disk in $d$ when $F$ is set using its radius. In particular the numerical bounds in the table use that convention.

By (4) the second equation of (9) implies $\sum_{\mathbf n}C(\mathbf n)\|f_{\mathbf n}\|_{A_{\mathbf n}}<\infty$. The same matrix bounds as for first derivatives now give uniform convergence of second derivatives in invariant frames. Thus $f$ is $C^2$ and
$$
     H e^f=E_*e^f,\qquad E_*=-\tfrac12\int\Gamma(f,f).
$$
The integral is with probability Haar. For real $d$ the fixed point is real by uniqueness or iteration. For complex $d$ the exponential still has no pointwise zero. The iteration with parameters on a smaller closed disk has uniform geometric convergence in $W$, giving holomorphic $f$ and $E_*$ in the open disk.

## 6. All eigenvectors and algebraic simplicity

The resolvent is compact at fixed volume by the diagonal kinetic operator and bounded perturbation. For any eigenvector write it as $e^f k$. Conjugation by the pointwise exponential gives
$$
       e^{-f}(H-E_*)e^f k=H_0 k-\Gamma(f,k).                       \tag{10}
$$
The same identity applies if the right side of (10) is constant, the possible first step of a Jordan chain.

For completeness these $k$ are in the coefficient spaces used below. Eigenvectors and potential first generalized vectors of $H$ are in all domains of powers of $H_0$. Multiplication by a fixed square shifts each of its four labels by at most one, so is bounded on each such domain with the graph norm. Indeed each input block has at most sixteen outputs and conversely, the kinetic weights $1+C$ have bounded ratios across each pair and each block map is bounded in $L^2$. Bootstrap with the eigenvector equation, then with the inhomogeneous equation. At fixed volume the coefficient norm of one block is bounded by a polynomial in $1+C$ times its $L^2$ norm. Use the Hilbert normalization in §2, expand in orthonormal bases of the invariant vertex spaces, and bound the sum of absolute coefficients by the Hilbert norm times the square root of the product of their dimensions. Both dimension products grow at most polynomially at fixed volume, as does the count of labelings below a kinetic cutoff. Consequently the eigenvectors have finite norm with weight $1+C$ in $A$. This space is closed under pointwise multiplication with a bounded bilinear norm since $C_\ell\le 2(C_n+C_m)$ in every fusion channel. Its exponential series converges, so multiplying by $e^{-f}$ preserves it. This proves the required regularity without uniform-in-volume Sobolev constants.

Let $z$ be the eigenvalue shift from $E_*$. Remove constants in $k$ and decompose $Qk=k_l+k_h$ into fundamental squares and the remaining nonconstant labels. Write $l=\|k_l\|_W$, $h=\|k_h\|_W$. There is **no spatial symmetry restriction** on $k$. Each low energy for $H_0$ is 6, and each high energy is at least 9. Indeed nontrivial gauge supports have minimum occupied degree at least two. A support on at most five links must be a square by the [cycle argument](WILSON_SQUARE_TANGENT.md#2-the-exact-four-link-equation), with all four labels the same by bivalence. A nonfundamental square costs at least 16.

For $\Re z<6$ put $\gamma=\max(0,\Re z)$. Applying $H_0^{-1}Q$ to (10) and moving the eigenvalue term to the left multiplies each block by $1-2z/C(\mathbf n)$. Its modulus is at least $1-2\gamma/C(\mathbf n)$. The right side is $2B(f,Qk)$. Apply (6) to $f_1,k_l$, then (4) for the rest, to obtain
$$
       (1-\gamma/6)l+(1-\gamma/9)h
          \le \frac{s-(1-a)F}{3}\,l+\frac{s}{3}\,h .                \tag{11}
$$
This also applies with $\gamma=0$ to a prospective generalized eigenvector in (10) with constant right side. If $l+h>0$, (11) implies (1). When $l+h=0$, $k$ is constant, giving only the leading ray and ruling out the generalized vector with nonzero constant right side. This proves algebraic simplicity and the spectral bound, with complex shifts included. For $\Re z\ge6$ the bound is automatic since $2\sqrt D+2(1-a)F=6-2(s-(1-a)F)\le6$.

## 7. Checks and scope

At $|d|=0.4$, $D=19/195$. The first term in (1) is greater than $0.936$ and so is the second. The [verifier](scripts/wilson_spin_gradient.py) checks all five table entries by rational inequalities. It also checks the two fusion moments, inequality (3) and path factor for the applicable labels among 2080 pairs. For the first two orders, fix the common link and collapse the remaining three links of each square to an independent Haar product. These are three sphere variables. The 24 vertices of the regular 24-cell have the Haar fourth moments, checked directly. By antipodal symmetry and contraction they also give the lower moments. The script evaluates the gradients in a left or right invariant orthonormal quaternion frame at all $24^3$ products. The squared $L^2$ norms of the two marked derivative channels are $9/64$ and $3/64$. Multiplication by their dimension products gives $9$ in both cases, as expected from the equal absolute coefficients. The same-square nonconstant gradient sum has squared $L^2$ norm one and squared coefficient norm $81$.

~~~sh
python3 -B scripts/wilson_spin_gradient.py --write
~~~

The [Lean arithmetic](scripts/CheckWilsonSpinGradient.lean) includes all-spin scalar inequalities with the second moment as input, the path comparison, the quadratic identity and the final two-sector comparison. The spin-network estimates, functional analysis and identification of the continuum problem are separate. The strong-coupling window in (1) does not remove the spatial lattice spacing.
