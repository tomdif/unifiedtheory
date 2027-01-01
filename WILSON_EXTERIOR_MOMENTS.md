# Wilson moments with a vertex-disjoint exterior weight

25 December 2026 AST · Proof for review · [Arb replay](scripts/wilson_exterior_moments.py) · [Scalar lemmas](UnifiedTheory/Audit/WilsonQuadraticVisits.lean) · [Transfer bound](WILSON_EXTERIOR_TRANSFER.md)

## 1. One free endpoint and two free endpoints

Work on the spatial $5^3$ torus with the magnetic $SU(2)$ Wilson probability, fundamental trace $\chi_1=2\tau$, plaquette factor $\exp(b\tau)$ and
$$
 a=0.835\le b\le B=0.842,\qquad c_j(t)=I_{j+1}(t)/I_1(t),\qquad u=c_1 .
$$
We use continuous values at zero. Multiply the law by any nonnegative integrable function $W$ of a specified set of links, with finite positive normalization. A free vertex is incident to none of these links. In particular, if the remaining words in a path expansion avoid the vertices of a word $w$, every vertex of $w$ is free for their product of squared traces. The estimates are uniform in this product.

For the intermediate estimates one may omit an interaction or change the priors on some links from unit quaternions to the projections of uniform $S^5$ onto the first four real coordinates. In these priors use quaternion conjugation for reverse traversal. Every factor has norm at most one. A link touching a free vertex has conditional field $h$ equal to $b$ times the sum of its at most four staples, with orientations and conjugations chosen to put the interaction in the form $h\cdot U$. In particular its conditional mean has norm at most $u(|h|)$. On $S^3$ this is equality. For the projected prior one can condition on the radius $r$ to use $r u(r|h|)\le u(|h|)$ since $u$ increases by the variance formula.

Let $K$ be the largest $\mathbb E u(|h|)^2$ over links touching a free vertex. Take such a link, fix a free endpoint, and expand its squared field. There are at most four diagonal terms of norm at most $b^2$. For an ordered pair of distinct staples, the perpendicular links at this endpoint are distinct and each occurs once. For the eight ordered pairs with different transverse axes, condition on all links except the first such perpendicular. Replacing it by its conditional mean and using Cauchy bounds the cross term in absolute value by $b^2\sqrt K$. For the four ordered pairs on the same transverse axis with opposite signs, the two perpendiculars share no face. Their conditional laws given the rest are independent, and Cauchy bounds the cross term by $b^2K$. These conditional statements use that neither variable occurs in $W$. Consequently
$$
 \mathbb E|h|^2\le B^2(4+8\sqrt K+4K).
$$

Write
$$
 D(s)=4+s/(6+s/8),\qquad
 f(s)=s/D(s)^2=\frac{s(s+48)^2}{144(s+16)^2}.
$$
The recurrence $I_j(t)-I_{j+2}(t)=2(j+1)I_{j+1}(t)/t$ gives $u(\sqrt s)^2\le f(s)$ by truncation. The derivative is $(s+48)(s^2+768)/(144(s+16)^3)$, and the tangent excess at $x$ over the value at $z$ is
$$
 f(x)+f'(x)(z-x)-f(z)=
 \frac{1024(x-z)^2(x+2z+48)}{9(x+16)^3(z+16)^2}\ge0 .
$$
Thus starting at $k=u(4B)^2$, replace $k$ twenty-four times by an upper bound for $f(B^2(4+8\sqrt{k}+4k))$. Induction gives $K\le k$. Here and below the numerical replay uses its internal enclosures before display rounding.

With **both** endpoints free, use one perpendicular at the initial endpoint of the first staple and the other at the final endpoint of the second staple. In every cross term the two chosen links share no face. Both occur once. The script verifies all incidences in one representative star, which suffices by symmetry. Thus for the full field and for the sum of any three staples, in either the deleted or restored law, the two mean square bounds are respectively
$$
 X_4=B^2(4+12k),\qquad X_3=B^2(3+6k).
$$
The resulting values are $k\le0.26503462$, $X_4\le5.09065604$, $X_3\le3.25429202$, $f(X_4)\le0.22400993$.

## 2. The adjoint moment of a single word

Take a word whose vertices are free. Select $p\ge2$ links occurring once in that word and pairwise on no common face. Integrating these links conditionally and using $\chi_1^2=1+\chi_2$ gives
$$
 \mathbb E |\chi_1(U_w)|^2
 \le 1+3\,\mathbb E\prod_{i=1}^p c_2(|h_i|).
$$
Each selected field depends only on the other, unintegrated links. The last expectation can therefore be taken in the original weighted probability. Bound the first two factors by Cauchy and all remaining ones by $c_2(4B)$. The recurrence gives
$$
 c_2(\sqrt s) \le \frac{s}{24+s+4s/(8+s/10)} .
$$
Indeed $c_2=1-4u(t)/t$ and the lower truncation of $u(t)/t$ ends at 10. For $0\le s\le16$, the function $s/(24+s+4s/(8+s/10))^2$ increases. Its derivative has the sign of $153600-s^3-96s^2-5760s$, positive even at 16. Write $M$ for its value at $16B^2$. Then $\mathbb E c_2(|h|)^2\le MX_4$, and the word costs satisfy
$$
 1+3 MX_4\le1.10661,\qquad
 1+3 c_2(4B)MX_4\le1.02997 .                                    \tag{1}
$$
With only one selected link retain $1+3c_2(4B)$. With none, use four.

## 3. A free square

Let $p$ be an elementary square with all four vertices free. Delete $p$'s own interaction and put $a_j=\mathbb E_{\rm del}\chi_j(U_p)/(j+1)$. In this law the four square links are conditionally independent given the rest. In particular $|a_j|\le c_j(3B)^4$. Signs of $a_j$ are unrestricted.

### The first harmonic

Use the [change of four radial dimensions](WILSON_ANGULAR_TRANSFER.md#5-a-pressure-estimate-by-changing-four-radial-dimensions). In the deleted law change the four square priors to projected $S^5$ and write aug for the result. With $W$ present in both partition functions the same identity holds,
$$
 a_1=(b/4)^4 R\sum_\sigma \mathbb E_{\rm aug}\tau(U_\sigma),\qquad
 R=Z_{\rm aug}/Z_{\rm del}
    =\mathbb E_{\rm del}\prod_{i\in p} 4u(|h_i|)/|h_i| .
$$
Indeed the integral of a single unnormalized fundamental vector at field $h$ is $h/4$ times the new radial partition function. Expand all four $h_i$ after integration. The 81 choices replace every square link by one of the three external staples. No remaining plaquette contains two changed links, and $W$ uses none.

In each detour retain links which occur once, touch one of the four free corners, and are pairwise on no common face. The histogram of maximum retained sizes $0,2,3,4$ is $2,16,8,55$. This is a search over actual three-link staples with their endpoints. For size at least two take the conditional means and apply Cauchy to two factors, bounding all other selected factors by $u(4B)$. The bound for the absolute sum is
$$
                   2+k(16+8u(4B)+55u(4B)^2).
$$

To bound $R$, in the ordinary deleted law choose one perpendicular in each of the three staples of link $i$. Take them at different ends for different transverse axes, hence they share no face. Given the other links they are independent, and each enters a different staple by an isometry. Each chosen link has unit norm, with mean squared conditional mean at most $k$. Retaining their conditional variances proves $\mathbb E_{\rm del}|h_i|^2\ge 3b^2(1-k)$. The function $G(s)=(4/D(s))^4$ is convex decreasing since its fourth root is $1/3+32/(3(s+16))$. Bound it by the chord between $0$ and $9b^2$ and use Hölder on the product. This gives
$$
 R\le 1-(1-G(9a^2))(1-k)/3\le0.86161909,\qquad |a_1|\le0.02176536 .
$$

### Higher harmonics and restoration

For $j\ge2$ the ratio $c_j(t)/u(t)$ increases, since it is a product of successive Bessel quotients, each a spherical mean. The function $s/D(s)^4$ increases up to 16 by differentiation. Conditional integration and Hölder now give
$$
 |a_j|\le c_j(3B)^4
       \frac{9B^2 X_3}{D(9B^2)^4u(3B)^4}.
$$
The fraction is at most $0.51326585$. Use these upper bounds $A_j$ for $2\le j\le11$ and the first harmonic bound for $A_1$. The remaining weighted tail $\sum_{j\ge12}(j+1)^2|a_j|$ is at most $T=2\cdot13^2((3B/2)^{12}/13!)^4$ by the positive series and a geometric comparison.

To restore the deleted face, divide its exponential tilt by its Haar mean. The resulting normalizer is $1+\sum_{j\ge1}(j+1)^2c_j(b)a_j>0$. The test for $\mathbb E\chi_1(U_p)^2\le Q$ is obtained by multiplying through by this normalizer and using the product rule for $\chi_2\chi_j$. At $Q=1.10359$ the verifier checks
$$
 3c_2(B)-(Q-1)+3T+
 \sum_{j=1}^{11}(j+1) A_j
 \left(\sum_{\ell=|j-2|,\,\mathrm{step}\ 2}^{j+2}(\ell+1)c_\ell(B)
 -(Q-1)(j+1)c_j(B)\right)<0 .                                   \tag{2}
$$
The inner sum contains $\ell=j$ for every $j\ge1$. Combining these coefficients gives $2-Q>0$, so the multiplier is nonnegative and increasing. This justifies both taking absolute bounds and using $B$. The tail uses $\sum_\ell(\ell+1)=3(j+1)$ on this range. Equation (2) proves the square estimate in the normalized law with exterior weight.

If another word touches a corner but no square edge, use the [uniform conditional estimate](WILSON_ENTROPY_EXTENSION.md#2-a-smaller-bound-for-the-plaquette-second-moment) $1.15$ instead. This distinction is needed in the shared-site insertion. The one- and two-link centered residual estimates on a lone square also retain the ordinary unweighted calculation.

The verifier additionally records an optional estimate $|\mathbb E\chi_1(U_p)-2u(b)|\le0.04191205$. Differentiate the normalized single-face tilt at fixed deleted law. The difference equals $2\sum_{j\ge1}(j+1)^2c'_j(b)a_j$ divided by the normalizer. Use $0\le c'_j(t)\le1$ by monotonicity and the covariance of $\chi_j/(j+1)$ with $\tau$, and for the first eleven terms use $(j/a-u(a))c_j(B)+c_{j+1}(B)$ by the Bessel derivative formula. The denominator is bounded below by $1-\sum_{j=1}^{11}(j+1)^2c_j(B)A_j-T$.

