# Six-link magnetic rows in the cubic transfer estimate

25 December 2026 EST · Proof for review · [Verifier](scripts/wilson_magnetic_hexagons.py) · [Interval record](data/wilson_magnetic_hexagons.json) · [Scalar Lean file](UnifiedTheory/Audit/WilsonMagneticHexagons.lean)

## 1. A larger sufficient remainder

Fix Wilson $SU(2)$ at $b=1.020$ on the $6^3$ spatial torus. The [Wave 118 suggestion](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE118_THEOREM_E118_1_CUBIC_B_LIFT.md) is to put a part of the residual six-link terms into the lower convex polygon used to estimate the excited trace. Here are bounds on the two quantities needed for that argument. The numerical inputs proposed in Wave 118 were hypotheses. We use weaker values and prove them below.

* In the [last row of the eigenvalue calculation](WILSON_EIGENVALUE_BUDGET.md#1-result-at-one-wilson-coefficient) the sufficient bound on $B_{\rm final}(<200)$ rises from $.04030$ to **$.05805$**.
* Including also the [27,216 eight-link cycles with two ears](WILSON_TWO_EARS.md), the sufficient bound on $B_{\rm oct}(<200)$ rises from $.01207$ to **$.02940$**.

Each remainder is the **raw uncentered diagonal trace** of the unlisted features in the stated degree range, in units of $H^2/Z_2$. Either estimate, if proved, gives $U(4;6^3)<.01030$ and hence [a lattice gap of at least $.0102$](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) for all rectangular spatial periods at least six. Both remainder inequalities remain open. The improvement uses no assumption on the operator norm of the unlisted terms.

## 2. Splitting the dressed residual

Use [the notation and normalization of the previous eigenvalue proof](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression). Put
$$
 c_j(x)=I_{j+1}(x)/I_1(x),\quad u=c_1(b),\quad a=2u,\quad w=u^4,\quad
 t=aw,\quad c=1+wa^2,\quad v(U)=e^{b\operatorname{Tr}U/2}/(2I_1(b)/b).
$$
The magnetic measure $\mu$ has weights $v$, while $\nu=L^2\mu/C_L$ has weights $H_2=v(1+tX)^2$, $X=\operatorname{Tr}U$. The letter $t$ defined here differs from the rotation parameter $2u^3$ in the earlier calculation.

Use $r$ for the boundary of two elementary faces $p,q$ meeting at an edge. With the two holonomies $U,V$ closed by the common edge as in [the path proof](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values), write
$$
 B_r^+=\operatorname{Tr}[(U-uI)(V-uI)^*],\qquad
 B_r^-=\operatorname{Tr}[(U-uI)(V-uI)] .
$$
These are $s+r$ and $s-r$ of [the shared-edge inequality](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra). Use $k=4$ for planar and $k=8$ for bent shapes with counts $1296,2592$. Let $\sigma_k=1.18,2.56$ and $\epsilon_k=.011,.013$ respectively, and give the two signs weights $1+1/\sigma_k,\epsilon_k$. Denote their sum by $b_k$. Include for each sign every subset $S$ of $I_r$, the faces avoiding all six boundary links, with feature $u^3 B_r^\pm w^{|S|/2}X_S$ before transfer and projection. This enlarges the negative-sign family where the common link also had to be avoided. Enlargements add positive operators.

Rotate on $I_r$ as in [the square argument](WILSON_SQUARE_OPERATOR.md#2-a-derivative-counts-all-the-square-factors). The new empty coordinate is $u^3 L\,\Phi_r B_r^\pm$ with
$$
          \Phi_r=\prod_{f\notin I_r}\frac{\sqrt c}{1+tX_f}.
$$
The other coordinates multiply it by $z_{S'}=\prod_{f\in S'}\sqrt w(X_f-a)/(1+t X_f)$ for nonempty $S'\subset I_r$. Write $J_0,J_+$ for the respective positive sums with the sign weights included, using the same scale $\alpha/\ell_0^2$, $T_\mu^{1/2}$ and projection $P$ as in that proof. They are distinct from the pure square variables. We shall prove
$$
 \boxed{\displaystyle
  \langle h,J_0 h\rangle\le .02514 z,\qquad
  \operatorname{Tr}J_+\le .01829,\qquad
  \operatorname{Tr}(J_0+J_+)\le .037778.}                            \tag{1}
$$
Here $Rh=z^2h$ for a unit vector of the actual scaled compression in the previous proof. The third bound is already [the total residual estimate](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra).

## 3. Deletions in different planes

The following comparison avoids a penalty on the magnetic partition, even with four faces in different orientations. Reduce a spatial weight from $H_2$ to $H_1=v(1+tX)$ or $H_0=v$, or delete it altogether. The partition function is at most the original times $c^{-1}$ per removed linear factor, counting both for a deletion.

Indeed $H_i-cH_{i-1}=t(X-a)H_{i-1}$ is character-positive for $i=1,2$ by the [positive coefficients of $(X-a)v$](WILSON_TWO_SLICE_SQUARE.md#2-deleting-both-faces-before-taking-an-absolute-value), and $v-1$ is character-positive. Absorb the claimed factors into the modified weights. Each replacement crossing a cut decreases the positive convolution on that link, and the same holds after tensor products and slice gauge averaging.

To handle simultaneous changes, transfer in the first axis. Write $K$ for the original positive crossing operator and $K_j$ for its modification on cut $j$, with $0\le K_j\le K$. The unscaled slice multiplications $V_j$ here contain all factors internal to slice $j$, including any modifications with their comparison factors. All are bounded and positive. Write $K_j=K^{1/2}D_jK^{1/2}$ with $D_j$ positive contractions. This follows directly by the dominated form on the range of $K^{1/2}$, extended by continuity and zero on the kernel. Cyclicity and Schatten Hölder give
$$
 \left|\operatorname{Tr}\prod_{j=1}^6 V_j K_j\right|
 \le \prod_{j=1}^6
       \left(\operatorname{Tr}(K^{1/2}V_jK^{1/2})^6\right)^{1/6}.     \tag{2}
$$
For example apply Hölder to $(K^{1/2}V_jK^{1/2})D_j$ and use the ideal inequality for each $D_j$. The kernels on this fixed volume are Hilbert–Schmidt. Each trace on the right repeats one transverse slice with **all** first-axis crossings restored. Its only modifications are perpendicular to that axis. They all cross cuts in the second axis, so apply the usual positive transfer order and six-factor Hölder there. The comparison follows.

For two open layers with the extra factors $1+wX_f Y_f$, the same argument allows any spatial face pair to be deleted on both layers, dividing by $c$ per deletion. The normalized comparison is $v(U)v(V)(1+wXY)\succeq c$ in character coefficients. All coefficients are nonnegative by the tensor product rule. In (2) include the extra temporal links between the two layers in each transverse slice and their plaquettes in the crossing operator when appropriate, as in the spatial transfer proof. No deletion affects a temporal plaquette.


## 4. The magnetic matrix for $J_0$

Take a row indexed by $r$ and a column indexed by $r'$ with either sign in each. First bound the absolute expectation under $\nu$ of $\Phi_r\Phi_{r'}B_r^\pm B_{r'}^\pm$. The prefactors remove one or two linear factors on each affected face and supply one $\sqrt c$ per removed factor. Delete the faces appearing in just one of the two geometrical pairs. A face in both is kept with its two linear factors removed. The numerator keeps the matrix insertions on deleted faces including their actual remaining scalar weights. The normalization cost, including all the $\sqrt c$ factors, is at most one by §3.

On each deleted face choose some of its three outer links. Each chosen link must belong to no other face of the two pairs. No retained face may join two chosen links. Condition on all other links. The chosen links are independent and each sees three intact spatial staples. For a face with $j$ chosen sides the norm of its integrated insertion, in quaternion norm, is at most
$$
       e+f_j\prod_{i=1}^j m_i,\qquad
       m_i=c_1(|A_i|),\quad |A_i|\le3B,\quad B=b+4t.               \tag{3}
$$
Here $A_i$ is the sum of its three external staple fields with lengths between $b$ and $B$ after replacing each surviving $1+t X$ by $e^{t X}$. The numbers rounded up are $e=.000881$ and $(f_0,\ldots,f_3)=(3.10,1.29234,1.09396,1.01676)$. The computation uses the [tighter recorded endpoints](data/wilson_magnetic_hexagons.json).

To derive (3) use $d_n=(n+1)c_n(b)$ with negative subscripts zero, and $C_n=(d_n+q(d_{n-1}+d_{n+1}))/(n+1)$ where $q=0$ or $t$. On that face the insertion is $(U-uI)v(U)(1+q X)$ or its adjoint. It has scalar leakage $|C_1-uC_0|$. By [the two output channels in the path expansion](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values), now multiplying the Hilbert–Schmidt norm by $\sqrt{(n+1)/2}$ for the input identity and the output quaternion normalization, put
$$
 L_n=(n+1)\max\left\{
 \tfrac12|n C_{n-1}+(n+2) C_{n+1}-2u(n+1) C_n|,
 \sqrt{n(n+2)/12}\,|C_{n-1}-C_{n+1}|\right\}.
$$
Use $f_j\ge\sum_{n\ge1}L_n(c_n(3B)/c_1(3B))^j$ for $j>0$ by monotonicity of the Bessel ratios. For $j=0$ use the supremum $(1+u)v(I)(1+2t)$. For the exponential replacements add to leakage the product of the full coefficient bound and
$\sinh(9(2t)^2/(2(1-2t)))$, by [the magnetic conditional error](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments). For truncation beyond 12, a source label $l$ must be at least 11. In $L_n$ it enters only $|n-l|\le2$, with $n+1\le 2(l+1)$. In either channel each of the three $C$ terms contributes less than $5(l+1)d_l$ by the displayed formula. Thus $100\sum_{l\ge11}(l+1)d_l$ suffices. Use the factorial majorant $c_l(b)\le(b/2)^l/(l+1)!$ and a ratio below $1/2$.

**A product estimate.** In the deleted magnetic measure, for any one chosen link and any two on the same deleted face,
$$
       m_i\le .577,\qquad E m_i^4\le .0486,\qquad
       E m_i^4 m_j^4\le .00243.                                    \tag{4}
$$
Indeed $m_i^4\le g S_i$ with $g=.0119 B^2,\ S_i=|A_i/B|^2$. The [magnetic iteration](WILSON_MAGNETIC_ROWS.md#4-magnetic-field-moments) permits zero, one or two linear factors on an interaction. The field multipliers on different staples are deterministic, at most one in $S_i$, and all bounds on off-diagonal averages are nonnegative. It gives $E S_i\le 3+6R$ with $R<.144001$. Write $P,N$ for its fourth-moment bounds on pairs and singles. For $S_i S_j$ the bound is
$$
     9+36R+4\sum_{k=2}^4 n_k(P^k N^{4-k})^{1/4}.
$$
To see this, expand both squared norms. For each of the nine choices of two distinct staples at each link, choose a single link or a consecutive pair in each of the four detours. No selected link may be used in another detour, and no plaquette may meet two selected groups. Integration and Hölder give the indicated factor with $k$ pairs. The checker enumerates all choices for each of the six unordered pairs of sides of one face. The counts $(n_2,n_3,n_4)$ are $(3,4,2)$ for adjacent sides and $(1,6,2)$ for opposite sides. After multiplication by $g^2$ the largest bound is $.002423619$. This step does not require independence between the two fields $A_i,A_j$.

Expand the product in (3). For a term with $n$ factors $m_i$, choose $j$ disjoint pairs on their own deleted faces and $i$ additional singles with $i+j\le4$. Hölder gives
$$
     .00243^{j/4}\ .0486^{i/4}\ .577^{n-2j-i}.
$$
Minimize over these choices. Each face has at most three selected links, so at most one pair per face is used. Multiply the result for the four insertions by 4 from the two traces. If the geometrical pairs have a face in common use only the two other insertions and an additional $(1+u)^2<1.55$ for the two copies of the common quaternion.

**Diagonal fallback.** On all entries Cauchy–Schwarz allows the maximum diagonal. For the original law $\nu$ a conditional link has second-representation mean of norm at most $D_2=c_2(4B)+\operatorname{err}(4)$ using the preceding magnetic error with four incident faces. Select two links on the boundary with no common face, for instance the two middle links. By $\chi_1^2=1+\chi_2$, the full trace of the outer product $UV^*$ has second moment at most $1+3D_2^2$. For $UV$ the same two selected links each occur just once, so this also bounds the other sign although the common link can occur twice. For a square $E_\nu(X_p-u)^2\le1+3D_2-3u^2$ since $E_\nu X_p\ge2u$ by the positive crossing insertion $(X_p-a)H_2$. Hence a diagonal bound is
$$
 \left(\frac{\sqrt c}{1-2t}\right)^{40}
 \left(\sqrt{1+3D_2^2}+2u\sqrt{1+3D_2-3u^2}\right)^2 <3.968 .
$$

**Rows.** For a representative of each shape enumerate the 3888 possible second pairs by hinge and two of its four incident faces. The code maximizes over the allowed choices of links in the sense of discarding componentwise dominated count vectors, then minimizes the resulting upper bounds. If two pairs have no contact at all, the choices factor into the two individual lists, verified to be $(3,3)$ for a planar pair and $(1,3),(2,2)$ up to exchange for a bent pair. The unweighted sums over the two column types are bounded entrywise by
$$
 \begin{pmatrix}
   7.904601 &20.933492\\
  10.466746 &75.768605
 \end{pmatrix}.
$$
The full [contact histogram](data/wilson_magnetic_hexagons.json) is included. Rotation, translation and reflection reduce every root of a given type to the representative. The absolute estimates work for any orientation convention on either sign.

Multiply column $k$ by $u^6 b_k/.97796^2$. This includes the squared sign weights in the Gram estimate, meaning the weights of the positive summands, and the factor from [the single-slice inequality](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression). More explicitly, if the amplitude weights are $\sqrt{b_{k,\pm}}$, use a positive Schur test vector with entries $\sqrt{b_{k,\pm}}$ times a constant for each shape. The matrix controlling the two constants is bounded by
$$
 \begin{pmatrix}
 .003290946 & .006582348\\ .004357651 & .023824754
 \end{pmatrix}
$$
with larger eigenvalue below $.02514$. In the single-slice step $\alpha\langle h,T_\mu h\rangle\le\ell_0 z$ by Cauchy–Schwarz on the actual compression, and $C_L/\ell_0\le1/.97796^2$. This proves the first part of (1).


## 5. Paying for nonempty rotated subsets

Drop the projection and bound the positive-degree trace by the sum with a factor $|S'|$ per term. Undo the rotation at all but one distinguished face $f\in I_r$. Use the two-layer probability of [the square calculation](WILSON_SQUARE_PRODUCTS.md#3-the-interpolation-reduces-the-problem-to-one-square). Apart from the polygon weights and the overall normalization, the resulting term is
$$
 \frac w c E_{\mathbb P}\!
   \left[B_r^\pm(X)B_r^\pm(Y)(X_f-a)(Y_f-a)
              \prod_{j\in I_r\setminus f}(1+w X_jY_j)\right].      \tag{5}
$$
Delete $p,q,f$ on both layers. The partition remaining, relative to the original untilted law, is at most $T/c^3$. To check this add all missing extra factors outside the three deletions by the positive subset expansion with identical deleted layers. Apply §3 to the three holes in the resulting complete tilt.

Keep the six outer matched links of the polygon for its conditional integration. On $f$ select as many sides as possible that are outside $p,q$ and do not meet a polygon boundary link on any retained face. They are conditionally independent matched pairs, independent also of the six-link conditional problem. The exact counts are

| Shape | One side | Two | Three | Four |
|---|---:|---:|---:|---:|
| Planar | 6 | 24 | 42 | 556 |
| Bent | 4 | 28 | 28 | 570 |

The two faces through the hinge other than $p,q$ are included. Conditional independence is used **only** at fixed exterior. For the separate $f$ integral we need a bound uniform in that exterior, since the fields of the polygon may depend on it.

Use the positive character coefficients $\alpha_j$ of $F=(X-a)v$. Put $M=\sum (j+1)\alpha_j=(2-a)v(I)$. At any selected side with unmodified pair matrix $K_{jk}$ and its actually tilted version $\widetilde K_{jk}$, use [the fourth power bound (8)](WILSON_TWO_SLICE_SQUARE.md#3-two-finite-pair-inequalities) at $s=t=z_1=9$ as an upper bound, followed by [the perturbation estimate](WILSON_SQUARE_PRODUCTS.md#4-a-coefficient-estimate-for-all-degrees). Here the $t$ of that bound denotes squared field length. This gives
$$
 \begin{split}
 W_*&=\left(.102817^{1/4}+1.114\cdot
        \frac{3(1+.0144)^2w(1+3c_2(4b))}{(1-.0144)^3}\right)^4,\\
 \sum_{j,k\ge1}\alpha_j\alpha_k\|\widetilde K_{jk}\|_4^4&\le W_* .
 \end{split}
$$
There are at most three incident extra factors. For $n$ selected sides, Schatten Hölder and then Hölder in $j,k$ give a uniform absolute bound $W_*^{n/4}M^{2-n/2}$ for the restored pair of insertions on $f$. The other $4-n$ matrices are unitary and contribute their dimension to the fourth power sum. From one to four selected sides the bounds are below $4.19821,1.29535,.39968,.12332$.

The remaining conditional contraction is exactly of the type bounded in [the planar](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares) and [the bent](WILSON_BENT_PATHS.md) proofs. In particular those proofs bound the **exterior mean of the absolute conditional contraction**, using the path matrix norms before averaging. No extra tilt touches the boundary and each selected polygon link has its same three spatial staples. Removal of $f$ elsewhere is allowed in the exterior estimates, which use only upper bounds on staple counts and full-geometry contact counts for retained detours. One may integrate the selected $f$ links back into the deleted law after using their uniform bound. The polynomial and Gaussian estimates for a split corner are unchanged.

Consequently relative to each shape's prior trace allowance the price of the nonempty coordinates is at most
$$
  \frac{w}{c^2}\sum_{n=1}^4 N_{k,n} W_*^{n/4} M^{2-n/2}
     < \begin{cases}.506247 & k=4,\\ .480925 & k=8.\end{cases}
$$
Multiplying these prices into the respective terms of [the total trace estimate](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra) gives $\operatorname{Tr}J_+<.018287$. This proves (1).

## 6. Recomputing the two tests

Use the [cubic proof](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split) with $H_*=.31858$. Include $x_B=\langle h,J_0 h\rangle$ as a further coordinate. With the old square gains $G_i$ of the corresponding test and $r_h$ the remainder **including** $J_+$ but excluding $J_0$, put
$$
 z^2\le\sum_i G_i x_i+x_B+r_h,\quad
 X=\min\{H_*,(\sum_i G_i x_i+x_B)/z\},\quad
 Y=(p\sum_i i2^{i-1}x_i+q x_B)/z.
$$
Use the following parameters. $E$ is the additional two-ear cost.

| Test | $p$ | $q$ | $m$ | $E$ |
|---|---:|---:|---:|---:|
| Original final family | $.00616$ | $.01362$ | $.16085$ | $0$ |
| Two-ear family | $.00709$ | $.01421$ | $.16422$ | $(8/7).012988$ |

In both cases insert the new segment $(.02514,q\cdot .02514)$ **after degree two**. The terminal slope $.19$ lies between the fifth and sixth square slopes. The [verifier](scripts/wilson_magnetic_hexagons.py) checks the slope order through 648 and the [eight vertices per test](UnifiedTheory/Audit/WilsonMagneticHexagons.lean), including the origin. Thus $X^3\le Y$ and $H_*^3\le Y+m(H_*-X)$. As before $z^4\le zY+m r_h$. Summing charges $q\operatorname{Tr}(J_0+J_+)+(m-q)\operatorname{Tr}J_+$ for the two residual parts together. Since $m\ge q$ the upper bounds in (1) suffice without a lower estimate for either trace.

The same nontrivial flux argument applies. The additional selected columns are neutral, and $2(.004532/3)+.000454+.061/1.67219<m$. If either proposed remainder bound $B$ in §1 holds, the corresponding contradiction is
$$
 .01030\ \le\
 p\cdot .191773+q\cdot .037778+(m-q)\cdot .01829+
 m\left(.00146+E+\frac{B+.000876}{1.67219}\right)+.004532^2/3
 < .01030 .
$$
Here $.00146$ bounds the second vertex contractions and higher representations, and $.000876$ bounds the [tail from degree 200](WILSON_OCCUPIED_TAIL.md). The unrounded allowance for $B$ exceeds $.0580651$ or $.0294236$ respectively.

Run `python3 -B scripts/wilson_magnetic_hexagons.py` to check the record at 160 and 256 bits. The [26 Lean declarations](scripts/CheckWilsonMagneticHexagons.lean) cover the displayed scalar comparisons, convex interpolation and final costs. The integration, incidence, representation bounds and numerical records are separate.

