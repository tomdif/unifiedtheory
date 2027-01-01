# Centering the complete elementary-square contribution at Wilson coefficient 1.02

25 December 2026 AST · Proof for review · [Middle-slice criterion](WILSON_MIDDLE_SLICE.md#4-a-normalized-replacement-on-a-finite-seed) · [Gemini Hunt 3G, §2.3](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3G_DYNAMIC_H2_SLAB_AND_2STEP_EXTERIOR.md) · [Long walks](WILSON_ALTERNATING_LINKS.md) · [Verifier](scripts/wilson_two_slice_square.py) · [Record](data/wilson_two_slice_square.json)

## 1. What is bounded

Take the ordinary four-dimensional $SU(2)$ Wilson coupling **$b=1.02$**, multiplying the half trace $\tau$. On a spatial torus with each period at least four, let $P$ be the open law on two spatial slices $X,Y$ joined by one temporal slab. For any elementary spatial plaquette $p$ put $\chi_p(X)=2\tau(X_p)$. Our estimate is
$$
 \boxed{0\le\operatorname{Cov}_P(\chi_p(X),\chi_p(Y))\le .030855.}    \tag{1}
$$
In the [open-chain notation](WILSON_MIDDLE_SLICE.md#4-a-normalized-replacement-on-a-finite-seed), $C_2$ is the positive covariance matrix with electric half-weights on both sides and $t_2=Z_4/Z_2^2$. Let $P_4$ be the coordinate projection onto the 375 fundamental square characters on $5^3$. At this spatial size we obtain
$$
 \boxed{\frac{\operatorname{Tr}(P_4 C_2 P_4)}{t_2}\le .03109.}      \tag{2}
$$
There are no other spin labels of total degree four there. Four strands must make a cyclically nonbacktracking word, which has to be an elementary square on this torus. All degrees of the **interactions** are included in (1)–(2).

A sufficient condition for the all-volume lattice result at this coefficient would be
$$
           \operatorname{Tr}((I-P_4)C_2(I-P_4))/t_2\le .02067 .     \tag{3}
$$
Indeed the two positive diagonal-block traces add to the full trace, and $U(4)\le(\operatorname{Tr} C_2/t_2)^2$ with $.05176^2<.00267929$. Then the [integer period argument](WILSON_SHARED_TRANSFER.md#6-summation-propagation-and-checks) applies. **Equation (3) is open.** Separate bounds on off-diagonal blocks would be needed if one used the Hilbert–Schmidt version without taking the full trace.

## 2. Deleting both faces before taking an absolute value

Use integer representation labels $j=0,1,\ldots$, dimensions $j+1$, representation matrices $D_j$, characters $\chi_j$, and
$$
 z(r)=2I_1(r)/r,\qquad c_j(r)=I_{j+1}(r)/I_1(r),\qquad
 u=c_1(b),\quad w(g)=e^{b\tau(g)}/z(b).
$$
Use continuous values at the origin. The density $w$ has character coefficients $(j+1)c_j(b)$. Thus
$$
  F(g)=(\chi_1(g)-2u)w(g)=2\partial_b w(g)
     =\sum_{j\ge1}\alpha_j\chi_j(g),\quad
  \alpha_j=2(j+1)\left[c_{j+1}(b)+(j/b-u)c_j(b)\right]\ge0.        \tag{4}
$$
The constant has vanished. Positivity follows by the [spherical variance argument](WILSON_MIDDLE_SLICE.md#2-a-positive-family-of-disjoint-readings) for monotonicity of the Bessel ratios. The factorial bounds justify the differentiated series and products.

Delete the interactions at $p$ on both slices and denote the resulting probability by $P^-$. We have
$$
 0\le\operatorname{Cov}_P(\chi_p(X),\chi_p(Y))
  \le\frac{\mathbb E_{P^-} F(X_p)F(Y_p)}
           {\mathbb E_{P^-} w(X_p)w(Y_p)}
  \le \mathbb E_{P^-} F(X_p)F(Y_p).                               \tag{5}
$$
The first sign follows from the positive electric kernel between identical magnetic layers applied to the centered character. For the next inequality subtract $2u$ on both layers in place of their common actual mean, adding a square. The denominator is at least 1 by spatial reflection. In detail, reflect across the middle of the links of $p$ along one of its two axes. Insert an arbitrary pair of characters at the removed faces. Each is a positive definite crossing kernel after gauging the matching of normal links to the identity. All other crossing factors have the same positivity, including those involving time. Both halves have equal weights. At the opposite plane use fixed tangential links for an odd period and a second gauged matching for an even period. This is the [single-seam argument](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection) with an additional open direction. Every term of the expansion of the denominator has nonnegative integral and the constant term is 1.

Gauge the temporal links to identity for conditioning, or keep them fixed and transport the second layer by them. In $P^-$, given everything except the eight spatial sides of the two squares, we have four independent **pairs**. Each pair has law
$$
 d\nu_{A,B}(g,h)\propto
        e^{b(A\cdot g+B\cdot h+g\cdot h)}\,dg\,dh,                 \tag{6}
$$
in real unit quaternion coordinates, with $A,B$ sums of three unit staples. Use the same orientation on the two linked sides. Define
$$
 M_{jk}=\mathbb E_{\nu_{A,B}}D_j(g)\otimes D_k(h),\qquad
 W(A,B)=\sum_{j,k\ge1}\alpha_j\alpha_k
                    \operatorname{Tr}[(M_{jk}^*M_{jk})^2].
$$
The expected product of characters at degrees $j,k$ is the trace of the product of four pair matrices, with adjoints on reversed edges. Schatten Hölder followed by arithmetic-geometric mean bounds it in modulus by the average of their fourth Schatten powers. Hence (5) is bounded by the average over the four sides of $\mathbb E_{P^-}W(A,B)$.

## 3. Two finite pair inequalities

The local inputs at $b=1.02$ are as follows. Write $s=|A|^2,t=|B|^2,z_1=A\cdot B$. The checks and analytic truncation estimates are in §§5–6.
$$
\begin{aligned}
 \big|\mathbb E_{\nu_{A,B}} g h^{-1}\big|^2
    &\le .094+.009(s+t) &&(|A|,|B|\le5),                           \tag{7}\\
 W(A,B)&\le .00415+.000034(s+t)+.000805st+.00345 z_1+.0018
                                &&(|A|,|B|\le3).                   \tag{8}
\end{aligned}
$$
The expectation in (7) is a quaternion, with Euclidean norm. The final $.0018$ in (8) covers the matrix truncation errors and every term with $\max(j,k)\ge3$. Retaining the sign of the scalar product in (8) is useful.

## 4. Bounding the field moments in the face-deleted law

A staple of a link is the three-link detour in a retained plaquette connecting its two endpoints. It has two perpendicular links and a central link parallel to the original. In this section keep the temporal links as separate variables until taking expectations. The staples in a scalar product have matched orientation.

Let $r$ be the maximum expected scalar product of two distinct staples of any one link, enlarged to include zero. A sum of $n$ staples has expected squared norm at most $n+n(n-1)r$. To control $r$, select the starting perpendicular and center of the first staple and the center and ending perpendicular of the second. These two pairs have no plaquette between them. Indeed the centers are separated by the difference of two different signed transverse units. A perpendicular meets the center of its own staple only, among the two centers. The two perpendiculars at opposite ends cannot be cofacial since the signed transverse units differ. This works also when one direction is temporal. Periods of length at least four suffice. The [incidence check](scripts/wilson_two_slice_square.py) includes open endpoints and the smallest periods.

Within each pair the only common plaquette is the one containing the original link. Given all the other links, multiply by the fixed side factors and if necessary invert a variable to put this pair into (6), with product along the detour equal to $gh^{-1}$ up to fixed isometries. The two remaining field lengths are now measured in units of $b$ and use only the **other** staples. Their transformations depend on fixed links and preserve the norms. For a spatial link at most four staples remain. For a temporal link at most five remain. A pair can contain at most one temporal link. Thus by (7), conditional independence of the two pairs and Cauchy,
$$
 r\le .094+.009(9+32r),\qquad r<.246 .
$$
For two spatial staples of a spatial link we can take
$$
 R=.22,\qquad .094+.009(8+24r)<R .                                \tag{9}
$$
The same $R$ bounds the unconditioned mean squared norm of the conditional product mean for **one** such pair, used below.

Let $m$ be the norm of the conditional mean of a spatial link given all others. If $x$ is the squared length of its field including $b$, then $m=c_1(\sqrt x)$, $x\le(5b)^2$ and $\mathbb E x\le b^2(5+20r)<10.321$. On this interval the scalar checks give
$$
 m^2\le .35+.0175(x-10.321),\qquad m^4\le .0119x.
$$
Consequently $\mathbb E m^2\le .35,\ \mathbb E m^4\le .123$.

For any side in §2 let $A,B$ be its two three-staple sums, with the second layer transported by the endpoint temporal links. We obtain
$$
 \begin{split}
 \mathbb E s,\ \mathbb E t &\le3+6R,\\
 \mathbb E(st)&\le9+36R+36(.123),\\
 \mathbb E z_1&\le 6R+3\sqrt{.35R}.                               \tag{10}
 \end{split}
$$
For the product, in each mixed term take the two centers on the first layer, and two perpendiculars at opposite ends on the second. They are all noncofacial, each occurs once, and conditioning replaces them by their vector means. Ordinary Hölder gives the fourth-moment cost. For $z_1$, the six terms with different transverse offsets use two pairs as in (9), one on each layer. The chosen centers have different positions and so share no temporal face. The perpendiculars are at opposite ends. For matching offsets use a pair on the first layer and the opposite perpendicular alone on the second. The transports are fixed in these conditionings, and Cauchy gives $\sqrt{.35R}$.

Equations (8) and (10) give the upper bound $.030854909$ for (1). For (2), $t_2\ge Z_2$ by log convexity of $Z_m$ with $Z_1=1$. In the single-slice spin expansion $Z_2$ is the sum of squared magnetic means weighted by the electric coefficients. The [15375 disjoint pairs on a common seam](WILSON_SWARM_SECTORS.md#2-interpreting-the-path-input) give
$$
             Z_2\ge1+1500u^6+246000u^{12}.
$$
Each product of the two square characters is a unit Haar vector with its own support, of weight $u^8$ and magnetic expectation at least $4u^2$. The single-square vectors have weight $u^4$ and mean at least $2u$. Thus the price for (2) is at most $375u^4\cdot .030854909/(1+1500u^6+246000u^{12})<.03109$.


## 5. Reproducing the pair inequalities

Here is the specification of the polynomial calculation in [the verifier](scripts/wilson_two_slice_square.py). Use $R_0=5$ for (7), $R_0=3$ for (8), with $x=|A|/R_0,\ y=|B|/R_0$. A common left and right rotation of $g,h$ brings the two field directions to $1$ and $d_\theta=\operatorname{diag}(e^{i\theta},e^{-i\theta})$ with $\cos\theta=z_1/(|A||B|)$. Indeed first make the initial direction identity and then conjugate the other one. These transformations preserve the Schatten powers and the norm in (7). Zero fields are covered by continuity. Set $\eta=e^{i\theta}$.

Use the unnormalized pair matrices $T_{jk}$ with density
$$
 e^{b(A\cdot g+B\cdot h)}\,w(gh^{-1})
$$
against Haar. Divide them by $T_{00}$ to obtain $M_{jk}$. In the symmetric power of degree $j$ use the monomial basis $e_0^{j-a}e_1^a$ of squared norms $1/\binom ja$ with the orthogonal symmetrization convention. Define
$$
 F_{jl}(x)=\int D_j(g)\otimes D_l(g)\ e^{b R_0 x\,\tau(g)}dg
      = \sum_{n=|j-l|,\,\mathrm{step}\ 2}^{j+l}
                      f_n(bR_0x)\,P_{jln},\qquad f_n(t)=2 I_{n+1}(t)/t.
$$
These are the Clebsch–Gordan projections. For the integer implementation use the matrix $K$ with column $(a,r)$ having diagonal $(j-2a)(l-2r)$ and entries $2a(l-r),2r(j-a)$ at $(a-1,r+1),(a+1,r-1)$ respectively, omitting zero terms. This is the total Casimir minus the two single Casimirs divided by two in the convention $C_n=n(n+2)$. Thus $P_{jln}$ is the Lagrange interpolation polynomial in $K$ selecting eigenvalue $(C_n-C_j-C_l)/2$. The verifier additionally tests idempotence and rank.

Only entries with $i+h=a+c$ occur in row $(i,h)$, column $(a,c)$ of $T_{jk}$. Remove the row phase $\eta^{k-2h}$, which is a left unitary. Then the entry is
$$
 \sum_{l\ge0}(l+1)c_l(b)
 \sum_{\substack{0\le r\le l\\s=r+a-i\,\in[0,l]}}
 (-1)^{s-r}\frac{\binom lr}{\binom ls}
 [F_{jl}(x)]_{is,ar}\,[F_{kl}(y)]_{h\,l-s,c\,l-r}\,
             \eta^{2s-l}.                                         \tag{11}
$$
Indeed the expansion of $\chi_l(gh^{-1})$ pairs $(D_l(g))_{sr}$ with $\overline{(D_l(h))_{sr}}$ times the squared-basis-norm ratio. Quaternion conjugate matrix entries of $D_l$ are given by reversing both indices with sign $(-1)^{s-r}$. In the second integral shift $h$ by the field direction on the left. Conservation of the summed index in $F$ gives both index restrictions and the phase in (11).

For (7), simultaneous diagonal conjugation makes $\mathbb E gh^{-1}$ diagonal. Its squared norm equals
$$
       |(M_{11})_{01,01}-(M_{11})_{01,10}|^2.
$$
This follows by expanding the upper left matrix entry of $gh^*$, and the removed phase is the same on both terms. For (8) use the full trace of the squared Gram matrix, summing separately on each conserved-index block. Adjoint entries in this basis are conjugate transposes times the ratio of the squared basis norms. The script multiplies each adjoint by four to keep the integer factors exact.

Use the following parameters $(J,L,N)$ for the largest external degree computed explicitly, largest temporal degree in (11) and largest polynomial degree of each radial series. The latter uses
$$
 f_n(t)=\sum_{p\ge n,\,p-n\ {\rm even}}
               \frac{(t/2)^p}{((p-n)/2)!\,((p+n)/2+1)!}.
$$
After forming (11), round every real coefficient of $x^p y^q\eta^d$ with absolute error less than $2^{-60}$ on that grid. Denote the resulting matrices in the chosen basis by $\widehat T$ and the ratios by $\widehat M$. Bounds below guarantee $\widehat T_{00}>.3$.

| Test | $(J,L,N)$ | sign test degrees in $(x,y,(1+\cos\theta)/2)$ | strictly positive coefficients |
|---|---|---|---:|
| (7) | $(1,8,23)$ | $(48,48,16)$ | 40817 |
| (8) | $(2,6,17)$ | $(70,70,25)$ | 131066 |

The first sign test uses $.093+.009(s+t)$ minus the displayed squared modulus for $\widehat M$, multiplied by $\widehat T_{00}^2$. The second uses the right side of (8) **without** $.0018$, less the weighted fourth powers of $\widehat M_{jk}$ for $1\le j,k\le2$, multiplied by $\widehat T_{00}^4$. Round $\alpha_j\alpha_k$ upwards in multiples of $10^{-8}$ for this test. The polynomial products are exact over integers after clearing these denominators and the common grid. In the one-variable encoding, the radial indices have strides $W,1$ and the frequency index has stride $W^2$ where $W=2JN+3$. This exceeds even the largest degree after multiplication by $st$. Center the frequency arrays at $L$ per matrix factor with one additional frequency of padding for $z_1$ in the fourth-power calculation. The verifier checks equality of coefficients for opposite frequencies. Convert the pair at frequencies $\pm d$ by $\eta^d+\eta^{-d}=2T_d(2v-1)$ where $T_d$ is Chebyshev and $v=(1+\cos\theta)/2$. In each of the three variables independently, convert a term $x^j$ to $\sum_{i=j}^n\binom{n-j}{i-j}x^i(1-x)^{n-i}$. Positivity of the resulting integers gives the tests on the full cubes, endpoints included.

## 6. Error budget

Here the norms are in orthonormal bases. Let $t=bR_0$, $w_l=(b/2)^l/(l+1)!$, and put $p=N+1$ and $a=L+1$. The error in each unnormalized matrix, including the scalar denominator, is bounded by
$$
 \begin{split}
 &2(a+1)^3 w_a f_{a-J}(t)^2\\
 &\quad +2 f_0(t)\frac{2(t/2)^p}{(p/2)!(p/2+1)!}
                        \sum_{l=0}^L(l+1)^3 w_l\\
 &\quad + 2(J+1)^2(N+1)^2(2L+1)2^{-60}<5\cdot10^{-7}.              \tag{12}
 \end{split}
$$
For the first term use the temporal expansion in orthonormal coordinates. There are at most $(l+1)^2$ combinations of two column/row indices, each a product of subblocks with norm bounded by $f_{l-J}(t)$ per block, since $l>J$ and $f_n/f_0=c_n$ decreases with degree. Use $c_l(b)\le w_l$. The ratio of successive majorants is at most $1/2$ from $a$ onward. For the second term, radial tails at each degree are at most twice the balanced factorial term displayed, since $p$ is even and successive balanced terms have ratio at most $(t/2)/(p/2+1)<1/2$. Orthogonal projections allow the maximum over degrees. Both full and truncated radial operator norms are at most $f_0(t)$. Finally conversion of a rounded entry to orthonormal coordinates costs a factor at most two, and the dimension is at most $(J+1)^2$.

The exact $T_{00}\ge e^{-b}/z(b)$ since each external Haar partition factor is at least one. The actual $M$ is a contraction. Dividing in (12) gives $\|\widehat M-M\|\le\epsilon=4\cdot10^{-6}$ after the common row phase is removed. The scalar product entry in (7) is a difference of two entries, hence has error at most $2\epsilon$ and the square error is at most $(1+2\epsilon)^2-1<.001$. In (8) telescoping the four factors costs at most
$$
     4(1+\epsilon)^3\epsilon
                 \left(\sum_{j=1}^2(j+1)\alpha_j\right)^2
                          < .00015531.
$$
For $m=\max(j,k)\ge3$ condition on the other spin in (6). The spin of degree $m$ has field of length at most $4b$, giving $\|M_{jk}\|\le c_m(4b)$. Writing $a_j=(j+1)\alpha_j$, the weighted fourth-power tail is at most
$$
 \sum_{m\ge3}a_m\left(2\sum_{1\le j<m}a_j+a_m\right)c_m(4b)^4
                   < .00157371.
$$
Beyond degree 12 drop the fourth powers, using $a_j\le 2(j+1)^2(j/b+1)w_j$ and ratio at most $1/2$ for this majorant. This completes the allowance in (8).

Run `python3 -B scripts/wilson_two_slice_square.py` from the repository root with python-flint. It uses Arb at 160 and 256 bits, exact integer polynomials and exact integer matrices. Repeating at another precision checks stability of the inequalities and rounding. The representation, conditioning and error arguments remain mathematical inputs for review.
