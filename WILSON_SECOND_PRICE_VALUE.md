# A position-space formula for the second Wilson price coefficient

29 December 2026 · Proof for review · [Periodic result](WILSON_SECOND_PRICE_COEFFICIENT.md) · [Open-box identification](WILSON_OPEN_PRICE_LIMIT.md) · [Finite checks](scripts/wilson_price_diagrams.py) · [Record](data/wilson_price_diagrams.json)

## 1. Formula

Let $G(x)$ be the four-dimensional infinite-grid Green function of the positive nearest-neighbor Laplacian, $Z=G(0)$ and $Y=G(e_1)=Z-1/8$. For direction $j$, use
$$
 G_{\pm j}(x)=G(x\pm e_j),\qquad
 H_j=G_{-j}-G_{+j},\qquad D_j=G^2-G_{-j}G_{+j}.
$$
For any two distinct directions $i,j$ the constant $c$ in $b\mathbb E A/V=9/2+c/b+o(1/b)$ is
$$
\boxed{
 c=15 Z-72 Z^2
  +36\sum_{x\in\mathbb Z^4}D_j(x)(2G(x)+G_{+i}(x)+G_{-i}(x))
  -12\sum_{x\in\mathbb Z^4}G(x) H_j(x)^2 .}                        \tag{1}
$$
All sums converge absolutely. This is a real-space evaluation of a coefficient known in lattice perturbation theory. The main analytic issue is showing it applies to the periodic Wilson expectation with $n\ge b$ and no formal exchange of the two limits. That issue belongs to the [periodic expansion](WILSON_SECOND_PRICE_COEFFICIENT.md) and [open-box identification](WILSON_OPEN_PRICE_LIMIT.md).

For comparison the pure-gluon part of [Athenodorou, Panagopoulos and Tsapalis, equation (14)](https://arxiv.org/pdf/0710.3856#page=4) gives a numerical coefficient of $0.1513826256$ per face after setting $N_c=2$, $g_0^2=4/b$. In our convention this is $c/6$, since the coupling $g$ used in the patch calculation is $1/\sqrt b$. That published number is a numerical cross-check, not an input to (1).

## 2. A Gaussian gauge at fixed open volume

Work on the full open cube from [the identification argument](WILSON_OPEN_PRICE_LIMIT.md#1-open-law) throughout the finite-dimensional expansion. Fix a root $o$. For link logarithms $x_e$ in a small chart take $\Phi(U)=D^* x$, valued in mean-zero vertex vectors. Use gauge transformations equal to one at $o$. Define $M(x)$ as the **negative** differential of $\Phi$ along left multiplication of these transformations, with domain the vertex vectors vanishing at the root. Thus $M(0)=D^*D$ with this domain and mean-zero range. Its determinant is nonzero, and the ratio of signed determinants stays positive near identity.

In the integral for $Z_\Lambda(g)$ we may insert a near-identity cutoff in the links and multiply by
$$
  \exp(-|\Phi(U)|^2/(2g^2))\,\det M(x)/\det M(0).
$$
This changes the partition function by a constant times $g^{3(V-1)}$ up to a relative error exponentially small at fixed volume. Indeed average the insertion over the rooted gauge group before integrating in the original links. Near the flat orbit, change variables from the rooted transformation to $\Phi$ in the chart. The determinant is exactly the volume correction since the tangent bases used for the differential have constant Haar volume. At the flat orbit the change of variables is invertible at the transformation giving the identity links. By the inverse function theorem and compactness it covers a common small ball once, with cutoff equal to one, on a smaller tube. There are no additional contributing branches for a sufficiently small chart, since a rooted transformation bringing all identity links into that chart is itself small by path multiplication at fixed volume. The rest has either $|\Phi|$ or the price bounded below by a positive constant. The argument also works after one parameter differentiation, with only polynomial losses.

Rescale $x=g a$. The quadratic part of the new action is
$$
                 \tfrac12(\|d a\|^2+\|D^*a\|^2)
                       =\tfrac12\langle a,\Delta_1 a\rangle.
$$
Use expectation $\mathbb E_0$ for this Gaussian. The three colors and the four link types are independent, with covariance the open inverse Hodge Laplacian. For a face $f$ let $A,B,C,D'$ denote the four signed vectors of its boundary in cyclic order from its least vertex. Write
$$
 1-\operatorname{Re}\big(e^{gA} e^{gB} e^{gC} e^{gD'}\big)
        =\tfrac12 g^2 |A+B+C+D'|^2 +g^3 V_f - g^4 W_f+O(g^5).
$$
Let $J_2$ be the coefficient of $g^2$ in the logarithm of the Haar density times determinant correction. There is no linear term by the traces below. Then
$$
  V c_\Lambda=\mathbb E_0 J_2+\sum_f\mathbb E_0 W_f+
                         \tfrac12\sum_{f,f'}\mathbb E_0 V_f V_{f'} .          \tag{2}
$$
For detail, the factor outside the rescaled partition integral is a constant times $g^{3(E-V+1)}$. The cubic exponential term integrates to zero by oddness. Expand its exponential to second order and take the logarithm. The resulting coefficient of $g^2$ equals that of $g^2$ in $b\mathbb E_\Lambda A=(g/2)\partial_g\log Z_\Lambda(g)$. This expansion can be differentiated at fixed volume by the same rescaled integral, since the quadratic part is positive definite and the chart can be chosen small enough for Gaussian domination of the Taylor remainders including one derivative. Away from the chart the errors are exponentially small. No uniform-in-volume expansion is being invoked.

## 3. The determinant and the root correction

Let $C_+$ add the endpoint values on an edge and $B_a$ be block diagonal on edges with $B_{a,e}v=a_e\times v$. Differentiation of the logarithm of $\exp(t\zeta_y)\exp(g a_e)\exp(-t\zeta_z)$ on $e=yz$ gives
$$
 M(g a)=D^*\left(D+g B_a C_++\tfrac13g^2 B_a^2 D\right)+O(g^3).
$$
In fact the coefficients of $\zeta_y$ in the derivative before negation are $I-g B_{a,e}+g^2 B_{a,e}^2/3$, and those of $-\zeta_z$ have the sign of the linear term reversed. This follows from the logarithmic differential $z/(e^z-1)$ at $z=\operatorname{ad}_{g a_e}=2g B_{a,e}$.

Put $J=\Delta_0^\dagger D^*$ on vertices, and $J^o(y,e)=J(y,e)-J(o,e)$. Then $M(0)^{-1}D^*=J^o$. Write $H^o=C_+J^o$. The linear trace vanishes by skewness. Since the trace of the product of two cross-product matrices is minus twice the dot product, the second logarithmic coefficient, including the exponential-coordinate Haar factor $\prod_e(\sin(g|a_e|)/(g|a_e|))^2$, is
$$
 J_2=-\tfrac13\sum_e |a_e|^2-\tfrac23\sum_e (D J)_{ee}|a_e|^2
                         +\sum_{e,l}H^o_{el}H^o_{le}\,a_e\cdot a_l.            \tag{3}
$$
The sign in the last term includes the $-1/2$ from the second derivative of the logarithm.

The open covariances are bounded by $C K_2(e,l)$, and the unrooted $H=C_+J$ by $C K_3(e,l)$ with the [distance convention](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives). In the last sum one may replace $H^o$ by $H$ at cost $o(V)$ in expectation. Indeed $H^o_{el}=H_{el}-2J(o,l)$, $\sum_l |J(o,l)|=O(m)$, and the mixed sums cost $O(m)$ by summability of $K_3 K_2$. The term with two root factors costs $O(m^2)$ even with the uniform covariance bound alone. This is why the mean-zero and rooted inverses give the same limiting density.

For bulk entries $(D J)_{ee}\to1/4$, by permutation symmetry and trace of the Fourier projection. The same-direction entries of $H$ tend to $H_j$ up to a common sign convention, with transpose of opposite sign. Only equal link directions contribute to the expectation. Thus the infinite-volume density from (3) is
$$
            -6Z-12\sum_x G(x)H_j(x)^2 .                            \tag{4}
$$
The passage uses dominated convergence and a vanishing boundary fraction. The unrooted double sum per link is absolutely dominated by $C K_8$.

## 4. The quartic term

Write $A_1,\ldots,A_4$ for the signed vectors $A,B,C,D'$ in §2. In the infinite-grid Gaussian limit each component variance is $Z$, the opposite pairs have component covariance $-Y$, and perpendicular types are independent. Quaternion multiplication gives three groups of terms in $W_f$. Their expectations are as follows.

* The four scalar parts give
$$
 \mathbb E_0\left[\sum_a |A_a|^4/24+
              \sum_{a<b}|A_a|^2 |A_b|^2/4\right]=16 Z^2+3 Y^2 .
$$
* Two vector parts and the remaining scalar parts give
$$
 \mathbb E_0\sum_{a<b}(A_a\cdot A_b)
 \left\{\tfrac16(|A_a|^2+|A_b|^2)+
                   \tfrac12\sum_{k\ne a,b}|A_k|^2\right\}=-28 ZY .
$$
  Only opposite pairs contribute. Each gives $-5 ZY$ in the first term and $-9 ZY$ in the second.
* Four vector parts give
$$
 \mathbb E_0\big[(A\cdot B)(C\cdot D')-(A\cdot C)(B\cdot D')
                         +(A\cdot D')(B\cdot C)\big]=-3 Y^2 .
$$

All three identities follow by Gaussian pairing. Local fourth moments are bounded up to the open walls. Thus the quartic term per site tends to $6(16 Z^2-28 ZY)=21Z-72 Z^2$.

## 5. The paired cubic terms

Let $[u,v,w]=(u\times v)\cdot w$ in this section. The cubic coefficient of the price is the sum of these triple products over the four ordered triples in the face. For directions $i<j$, write the link fields $a_i(x)$ and $a_j(x)$ at the face base $x$. Substitution of the boundary signs gives
$$
\begin{split}
 V_f={}&[a_i(x),a_i(x+e_j),a_j(x)+a_j(x+e_i)]\\
       &+[a_j(x),a_j(x+e_i),a_i(x)+a_i(x+e_j)] .
\end{split}
$$
An internal Gaussian pairing in a triple product vanishes by antisymmetry and color symmetry. All three contractions must connect the two products. The expectation of their product is six times the determinant of the $3\times3$ matrix of cross-covariances in one color. Thus it vanishes unless both triples use the same two directions with the same repeated direction. In particular terms from different face orientations vanish, and the two summands in the display do not mix.

For the first summand paired with itself at separation $x$ in the infinite-grid limit, the two repeated-direction entries give the determinant $D_j(x)$, and the remaining covariance is $2G(x)+G_{+i}(x)+G_{-i}(x)$. The second summand interchanges $i,j$, giving the same total after summation. These pairings are dominated by $C K_6$ even in the finite open cube. The limiting density in (2) is therefore $36\sum_x D_j(x)(2G(x)+G_{+i}(x)+G_{-i}(x))$, from six orientations, two triples, the factor six and the prefactor $1/2$.

Adding (4) and the quartic term proves (1) by [the open-box limit (2)](WILSON_OPEN_PRICE_LIMIT.md#1-open-law).

## 6. Numerical check

The [replay](scripts/wilson_price_diagrams.py) uses scalar inverse Fourier transforms on periodic grids with the zero mode removed to approximate $G$ in (1). This is a quadrature for the infinite-grid formula. It is not an expansion of the finite periodic theory around a single flat connection. On a side-40 grid it gives $c/6=0.1513825084$. The difference from the displayed perturbative reference value is about $1.2\times 10^{-7}$. These decimals are diagnostics. No numerical extrapolation enters the analytic equality.

