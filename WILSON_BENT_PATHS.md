# Two coupled corners on the boundary of perpendicular squares

25 December 2026 (New York) · Proof for review · [Interval and incidence checker](scripts/wilson_bent_paths.py) · [Record](data/wilson_bent_paths.json)

## 1. The bound

On the $6^3$ Wilson cube at $b=1.020$ let $p,q$ be perpendicular elementary squares sharing one link. Let $r$ be the six-link boundary of their union. There are 2592 such choices. For full fundamental traces write
$$
 B_r=\chi_r-u(X_p+X_q)+2u^2,\qquad
 u=I_2(b)/I_1(b),\quad w=u^4,\quad a=2u,\quad c=1+wa^2.
$$
In the two open layers with probability $\mathbb P$ let $I_r$ consist of all squares with no boundary link of $r$. Use $X_S=\prod_{p'\in S}X_{p'}$ and $T=\mathbb E_{\mathbb P}\prod_{p'}(1+wX_{p'}Y_{p'})$. Write $\|f\|_{\mathbb P}^2=\mathbb E_{\mathbb P} f(X) f(Y)$. Then
$$
 \boxed{\displaystyle
 \|B_r\|_{\mathbb P}^2 < .034437,\qquad
 \sum_{S\subset I_r} w^{|S|}\|X_S B_r\|_{\mathbb P}^2
 \le \frac{T}{c^2}\,C_b^2,\qquad C_b=.195089 .}                    \tag{1}
$$
The second estimate includes every subset even when some square factors share links. Here $B_r$ is a specified subtraction. The linear terms needed for the physical loop $\chi_r$ still have to be included. These bounds alone do not settle the [remaining trace question](WILSON_MAGNETIC_DEGREES.md).

## 2. Separating the two corners exactly

Follow [the planar path proof §§2–3](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values) through deletion of $p,q$ on both layers. For the second inequality in (1) use the partial tilt by $\prod_{p'\in I_r}(1+wX_{p'}Y_{p'})$ throughout. The [normalization argument](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares) still holds. Reflection bisecting the common link exchanges its endpoints, preserving $I_r$. Thus for the first estimate the deleted normalization relative to $\mathbb P$ is at most one. For the second it is at most $T/c^2$, by restoring the interactions on both squares with their own extra factors. The two-layer coefficient of the constant is $c$ per restored square, all the other character coefficients are nonnegative, and the remaining missing factors can be added by the positive subset sum.

Orient the shared edge along axis 0 and the two squares towards positive axes 1 and 2. The two outer paths each consist of a side link, an axial middle link and an inverted side link. After deletion each of the six links sees exactly three spatial staples. Two remaining faces on **each** layer couple the paths, one at each end of the shared edge. Each joins two side links and has two links outside the boundary. There are no other such contacts. The verifier checks this incidence. No extra tilt factor touches a boundary link.

For one corner with exterior fixed the interaction is $\exp(b g\cdot O f)$ for two unit quaternions $g,f$ and an orthogonal map $O$. Insert an independent four-dimensional standard Gaussian $\xi$ using
$$
 e^{b g\cdot O f}
 =\int \exp(\sqrt b\,\xi\cdot(g+O f)-b)\,d\gamma_4(\xi).
$$
Do this at all four corners. Given the exterior and the four new variables, the six matched pairs are now independent. Conversely, given **all original links**, the new variables are independent Gaussians with respective means $\sqrt b(g+O f)$ and identity covariance. In particular for either side link the effective spatial field in staple units, seen under the extended law, has the representation
$$
         A'=A+g+N/\sqrt b,                                        \tag{2}
$$
where $A$ is its original three-staple field in the deleted law, including $O f$, and $N$ is standard Gaussian independent of the links. For the other layer the field is $B'=B+h+N'/\sqrt b$, in common temporal frames, with independent $N'$. The two side links of a single corner have correlated noises. No independence of these noises is used.

## 3. Moment estimates after the split

Use $s,t,v$ as upper bounds on $\mathbb E |A|^2,\mathbb E |A|^2 |B|^2,\mathbb E A\cdot B$, and also $s$ on $\mathbb E |B|^2$. Use $\rho$ as an upper bound on the expected scalar product of two different staples at one link, allowing one spatial and one temporal. With the temporal links random this is the [staple comparison](WILSON_WINDING_MOMENTS.md#3-iterating-the-pair-estimate), so $\mathbb E A\cdot h,\mathbb E B\cdot g\le 3\rho$ in temporal frames. All moment bounds here refer to the probability with the two squares deleted, before the Gaussian extension.

| Input | $s$ | $t$ | $v$ | $\rho$ |
|---|---:|---:|---:|---:|
| [Original](WILSON_WINDING_MOMENTS.md#4-moments-for-a-spatial-link-across-time) | 4.0142 | 16.815 | 1.369 | .19477 |
| [With the extra factors](WILSON_DRESSED_RECTANGLES.md#3-the-product-of-a-rectangle-with-squares) | 4.19017 | 20.03822 | 1.69662 | .22530 |

The verifier uses unrounded entries in the second row. Given all other original links, $g$ has exponential field $b(A+h)$. With $c_j(x)=I_{j+1}(x)/I_1(x)$ use
$$
 \left|\mathbb E[A\cdot g\mid\text{rest}]\right|
 \le |A|c_1(b(|A|+1))\le .20|A|^2+.35
$$
by a 4096-interval monotone check for $0\le |A|\le3$. Here neither $B$ nor $h$ depends on $g$ as a coordinate. Write
$$
 d=.20s+.35,\quad e=.20t+.35s,\quad f=.20\sqrt{st}+.35\sqrt s .
$$
The expectation of $A\cdot g$ is at most $d$ and with multiplier $|B|^2$ at most $e$. With multiplier $B\cdot h$ it is at most $f$ by Cauchy–Schwarz on $\mathbb E |A|^2 |B|$. Also $\mathbb E g\cdot h\le c_1(4b)$.

Set $l=1+4/b$. Upper bounds on the same three moments with $A',B'$ in place of $A,B$ are therefore
$$
  S=s+l+2d,\qquad
  T_*=t+2ls+l^2+4(e+ld)+4f,\qquad V=v+6\rho+c_1(4b).
$$
This follows by first integrating the two independent noises in (2). We also have
$$
 \mathbb E |A+h|^2\le W=s+1+6\rho,\qquad
 \mathbb E |A+h+g|^2\le X=W+1+2d+2c_1(4b).
$$
In the tilted case the rounded bounds on $S,T_*,V,W,X$ are $11.48780,140.98549,3.71220,6.54191,11.24564$.


## 4. Representation matrices on the enlarged range

Let $K_{jk}$ be the conditional expectation of $D_j(g)\otimes D_k(h)$ at one matched pair in the new conditioning, with field arguments $A',B'$ at a side link and $A,B$ at a middle link. Write $E_{jk}$ and $M_{jk}$ for upper bounds on $\mathbb E\operatorname{Tr}|K_{jk}|^6$ at side and middle links respectively. At the middle use [the planar estimates](WILSON_RECTANGLE_PATHS.md#4-low-degrees-and-a-tail) with the appropriate inputs from §3.

For $|A'|,|B'|\le9$ the truncated matrix with radial cutoff 37 and temporal cutoff 10 satisfies
$$
 \operatorname{Tr}|\widehat K_{jk}|^6\le
 10^{-9}\left(p_0+p_1(|A'|^2+|B'|^2)+p_2 |A'|^2 |B'|^2+p_3 A'\cdot B'\right).
$$

| $j,k$ | $p_0$ | $p_1$ | $p_2$ | $p_3$ |
|---|---:|---:|---:|---:|
| 1,1 | 2800000 | 0 | 197000 | 1315000 |
| 1,2 or 2,1 | 90000 | 2000 | 50000 | 120000 |
| 2,2 | 100 | 1 | 9750 | 0 |

For each row the checker tests 3138750 strictly positive integer Bernstein coefficients at degrees $(224,224,61)$ with the same projection and matrix conventions as in the planar proof. The operator norm error is below $4\cdot10^{-6}$. The polynomial majorant is nonnegative even beyond the tested range by $4p_0p_2\ge ((p_3-2p_1)_+)^2$. Thus we may bound its integral on the tested event by the unconditional moments in §3.

At either side field the Gaussian tail in (2) is maximized at a shift of length four. Indeed the Gaussian probability of a ball about a displaced center decreases in the displacement, by integrating intervals parallel to the displacement. With $x=81b/2$ and $v_0=16b/2$, the probability that one given field exceeds nine is at most
$$
 e^{-v_0-x}\sum_{k\ge0}\frac{v_0^k}{k!}
                       \sum_{i=0}^{k+1}\frac{x^i}{i!}
 <.000000762 .
$$
To see the formula, the moment generating function of $b|A'|^2$ at shift four is $(1-2t)^{-2}\exp(v_0((1-2t)^{-1}-1))$. Expanding the exponential gives a Poisson mixture of central chi-squares with $4+2k$ degrees of freedom. The verifier keeps $k<55$ and bounds the remaining Poisson mass by twice its first term. For the bad event use $\|K_{jk}\|_{\rm op}\le1$ and the two-field union bound. With $D_{jk}=(j+1)(k+1)$ this yields
$$
 E_{jk}=
 \left[\left(10^{-9}(p_0+2p_1 S+p_2 T_*+p_3 V)\right)^{1/6}
   +4\cdot10^{-6} D_{jk}^{1/6}\right]^6
 + D_{jk}\Pr_{\rm up}(\text{either field exceeds nine}).
$$

## 5. Higher representations and the path contraction

For $i=\max(j,k)\ge3$, assume $j=i$ by symmetry. Condition on the time partner $h$ in the matched-pair integral. By the spherical integral, Jensen's inequality and unitarity,
$$
  \mathbb E\operatorname{Tr}|K_{jk}|^6
       \le D_{jk}\,\mathbb E\,c_i(b|A'+h|)^6 .
$$
The formula at the middle uses $A$ in place of $A'$. Use $c_i\le c_3$ and the scalar bounds
$$
 c_3(br)^6\le 2.85\cdot10^{-10} r^8\quad(r\ge0),\qquad
 c_3(br)^6\le 7.4\cdot10^{-7}r^2\quad(0\le r\le4).
$$
For $r\le1$ these follow from $c_3(br)\le (br/2)^3/24$. The checker uses monotonicity on 8192 and 2048 intervals from one to sixteen and four respectively. Above sixteen the first bound follows from unitarity.

For $y=|A+h+g|^2\le25$ the conditional eighth moment with the Gaussian noise added is
$$
 G(y)=\sum_{j=0}^4\binom5{4-j}\frac{4!}{j!}(2/b)^{4-j} y^j ,
$$
by the fourth derivative of the generating function in §4. Convexity and §3 give
$$
 E_{jk}/D_{jk}\le 2.85\cdot10^{-10}
       [G(0)+(G(25)-G(0))X/25],\qquad
 M_{jk}/D_{jk}\le\min(7.4\cdot10^{-7}W,c_i(4b)^6).
$$

Use the [centered matrix expansion and its multipliers $L_j$](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values) of $(U-uI)v(U)$ on both layers of one outer path. Conditional independence in §2 gives a product of two side matrices and one middle matrix, with unitary transports. By Schatten Hölder and ordinary Hölder, all with exponent six, its $L^2$ Hilbert–Schmidt norm after the two linear maps and summation is at most
$$
             C=\sum_{j,k\ge1} L_jL_k E_{jk}^{1/3} M_{jk}^{1/6}.
$$
The other path has the same bound. The conditional numerator for the two paths is a trace pairing, so Cauchy–Schwarz gives $C^2$ after averaging. For $\max(j,k)>12$ discard all matrix gains and use the factorial tail of $L_j\sqrt{j+1}$ from the planar proof.

| Calculation | $j,k\le2$ | Rest | $C$ | $C^2$ |
|---|---:|---:|---:|---:|
| Original | .173068 | .012505 | .185572 | .034437 |
| With the extra factors | .182313 | .012776 | .195089 | .038060 |

Applying the two normalization estimates in §2 proves (1).

~~~sh
python3 -B scripts/wilson_bent_paths.py
~~~

The full replay tests all three sign arrays at 160 and 256 bits. The optional flag **--quick** omits precisely those arrays, keeping the radial, tail, geometry and summation checks. The sign tests and scalar bounds supply numerical parts of a mathematical proof for review.

