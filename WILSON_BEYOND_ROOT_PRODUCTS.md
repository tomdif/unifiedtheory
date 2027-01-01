# Separated Wilson energies on the larger weak-coupling window

29 December 2026 · Proof for review · [Conditional replacement](WILSON_BEYOND_ROOT_PRICE.md) · [Spectral use](WILSON_BEYOND_ROOT_SPECTRUM.md)

## 1. Gaussian comparison for smooth curls

Let $B=\sqrt b$, $g=B^{-1}$, $S=B^{51/50}$ and work with the period margins and patch assumptions of [the conditional estimate](WILSON_BEYOND_ROOT_PRICE.md#1-conditional-replacement) enlarged by fixed constants as needed. Take $1\le r\le S$, $t=\log_2 r$ and $T=\log_2 S$. In a single cube of side a sufficiently large multiple of $S$ define the readings
$$
                Z_i(x)=r^2(d M_t x)_{f_i}^{\alpha_i}
$$
at a fixed list of face locations in a box of diameter at most $S$, with a specified color at each face. For a fixed polynomial $P$ and information $\mathcal E$ exterior to the large cube, we claim
$$
   \left\|\mathbb E[P(Z(a))\mid\mathcal E]
                            -\mathbb E_G P(Z(G))\right\|_p
              \le C_{p,P}((r/S)^2+B^{-4/5}),                       \tag{1}
$$
where $G$ is the free transverse Gaussian link field with covariance $C$ in each independent color as in [the shell construction](WILSON_SMOOTH_LINK_SHELLS.md). In particular $dG$ has covariance $\Pi=d C d^*$. The stated estimate is for polynomials of a fixed number of readings, so the normalized constant can depend on their coefficients and degrees.

At time $0\le s\le T$ put $u=2^s$ and
$$
               h_s(x)=\mathcal H_s(P\circ Z)(x)
$$
with the Gaussian contraction operator of [the polynomial calculation](WILSON_RUNNING_POLYNOMIALS.md#1-algebra). Thus $\dot h_s=\tfrac12\dot C_s:\nabla^2 h_s$. This remains a polynomial of the readings with bounded coefficients, since $C_s\le C$ and each variance for a row $Z_i$ is at most $r^4\|M_t\|_2^2\le C'$ by the curl projection. The readings of $Y_s=M_s a+\eta_s$ have uniformly bounded fixed moments. For the Gaussian part use $C_s M_s\le C$. For $M_s a$, if $u\le r$ use $M_s$ as a bounded absolute row sum on the tested $d M_t a$ values, each $O_p(r^{-2})$ before normalization. If $u\ge r$, reverse the roles and obtain $O_p((r/u)^2)$ after normalization.

We need the following absolute row bound,
$$
       \|Z_i\dot C_s\|_1\le C D(u,r),\qquad
             D(u,r)=
       \begin{cases}
         u^4/r,& u\le r,\\
         r^2 u,& u\ge r .
       \end{cases}                                                   \tag{2}
$$
Here $Z_i$ denotes the linear row. For $u\ge r$, use the first difference of $\dot C_s$ and the absolute row sum of $M_t$. For $u\le r$, the symbol of $\dot C_s$ vanishes to order at least two at zero by divisibility of $\dot M_s$ by $\lambda^2$. Thus its entries have zero sum and zero first spatial moments. Its absolute second spatial moment is $O(u^4)$ by (2) of the shell construction and the support bound. Convolve against $d M_t$ after subtracting constant and affine translations of that row. The $\ell^1$ remainder for a shift by $z$ is at most $C|z|_1^2 r^{-3}$ by telescoping first differences and using the absolute second differences of $d M_t$. This also holds for negative steps by comparing backward to forward first differences. Multiply by $r^2$ to obtain (2).

By [the interpolation identity (1)](WILSON_FUTURE_TEST_IDENTITY.md#1-identity), the derivative of the conditional expectation of $h_s(Y_s)$ is the expectation of $\nabla h_s(Y_s)\dot C_s F^{\rm ex}(a)$ up to negligible errors. The row divided by $D(u,r)$ has bounded absolute row sum in all fixed moments, by (2) and the bound on the readings. Replace $F^{\rm ex}$ by $F_s(Y_s)$ using [the weak force estimate (3)](WILSON_FUTURE_ERROR_ESTIMATE.md#2-iteration-in-the-weak-equation) with $H_*=S$. The integrated error costs at most
$$
                    C_p\ell S^3 B^{1/25}(B^{-5}+B^{-2}S^{-3})
                                               =O(B^{-9/5})
$$
since $D(u,r)\le S^3$. The force polynomial itself has maximum over all relevant sites of size at most $C_{p,\eta}B^\eta g u^{-3}$ in moments, by [the four bounds (1)](WILSON_RUNNING_FORCE_BOUNDS.md#1-target) and $u\le S$. Its integrated term is $O_p(B^{-9/10})$ by taking small $\eta$, since $D(u,r)u^{-3}$ is at most $u/r$ below $r$ and $(r/u)^2$ above it. This integrates against $ds=du/(u\log 2)$ with a uniform bound.

At the terminal time, integrate the auxiliary Gaussian and the Gaussian in $\mathcal H_T$. Their combined covariance before applying $Z$ is $(1-M_T^2)C$. The remaining shift $Z(M_T a)$ is $O_p((r/S)^2)$ by the row estimates above. The missing covariance $M_T^2 C$ on the readings has all entries bounded by $C(r/S)^4$ by the momentum integral of $M_T^2$ and $|M_t|\le1$ with the curl projection. Expand the fixed polynomial by ordinary multiplication and Gaussian pairings. This proves (1).

## 2. Smaller conditional replacements

In the present period setup we may use (1) of [the conditional price estimate](WILSON_BEYOND_ROOT_PRICE.md#1-conditional-replacement) also for $1\le R<13\lfloor B^{99/100}\rfloor$ with the following details. Obtain the smaller charts, including the scaled log and primitive sup bounds for any fixed small exponent off negligible events, by [restriction of the large chart](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart). In the interior of such a smaller section the moment input (6) of the shell construction needed for the weak force estimate holds with arbitrarily small slack $B^\eta$. Indeed the scaled logs are $d^*\Theta$ with $\sup|\Theta|\le B^\eta$ on the high probability event. Apply the derivative of the convolution kernel to $\Theta$, including for the zeroth bound on $M_s a$. This directly gives the normalized sup bounds on the fields and their two differences, with arbitrarily small slack. The independent Gaussian estimate stays the same. The proof of the weak force estimate already allows precisely this slack after multiplication of any fixed number of terms. The local face Taylor error can similarly use $O_p(B^\eta g^5)$. These estimates prove the error in (1) of the conditional price proof at all smaller radii. For the $O_p(R^{-4})$ norm of the terminal square without slack use [the smooth curl comparison](WILSON_SMOOTH_CURL_COMPARISON.md#1-estimate) to the large section. There $R^2 d M_{\log_2 R} a$ has bounded moments by the signed link tests.

The comparison just used applies also at larger allowed $R$. The error in each normalized squared norm on passing from a smaller to the large frame is $O_p(B^{-9/10})$ by taking $A\le B^{1/1000}$ in (1) there, then using the uniform moment bound of the normalized vector in the large frame. Reroot to compare if needed. The local predictions remain conditional on links exterior to their **own** cubes.

## 3. Product result

For $k\ge2$ fixed, take faces in a box of diameter at most $S/8$, allowing repetitions, and put $m$ equal to one plus the shortest maximum-norm distance between distinct **list indices** at their face bases. Write $Q_f=|(dG)_f|^2/2$, $X_f=b(1-\operatorname{Re} U_f)$ and use a circle for subtraction of the ordinary mean in the respective law. Then
$$
 \boxed{\displaystyle
 \left\|\mathbb E\left[\prod_{i=1}^k X_{f_i}^\circ\mid\mathcal E\right]
                           -\mathbb E_G\prod_{i=1}^k Q_{f_i}^\circ\right\|_p
       \le C_{p,k}m^{-4k}\big((m/S)^2+B^{-4/5}\big).}                \tag{3}
$$
For bounded $m$ apply (1) at $r=1$ where $M_0=1$. Replace each energy by the half-square of the log curl on the large cube with moment cost $O_p(g)$ by bounded individual moments and Taylor expansion.

Otherwise take $r=c_1 m$ with a fixed sufficiently small $c_1>0$ that $r\ge1$ above the bounded range, the cubes of §2 including all required margins are disjoint and no plaquette meets two of their interiors. Each cube is contained with room in the large working cube. Condition on all links outside the separate interiors. By the Wilson density the conditional laws factor. Each conditional law depends only on its own collar, so the conditional mean of a local reading there is the same as when all exterior links of that one cube are specified. The same argument applies to the whole-lattice specification. Use §2 with $R=r$ to replace the centered conditional means by those of the local centered terminal squares. Each conditional mean has size $O_p(r^{-4})$ and each error has size $O_p(B^{-4/5}r^{-4})$. Telescope, use Hölder, and condition down to $\mathcal E$. This gives the expectation of the product of the local centered terminal squares to the stated order.

Now change each squared norm to the common frame by §2, use (1) for the resulting polynomial of normalized readings, and use (1) with trivial exterior for their ordinary means. After restoring $r^{-4}$ per factor we have reduced the comparison to the Gaussian half-squares with the $M_t$ filters. Pairings wholly within any one square cancel against its centering. Every cross covariance agrees exactly with the original two-face covariance by the compact identity $\Pi(I-M_t)=d C_t d^*$ and separation, applied to the two ends successively. This proves (3).

In particular the ordinary two-face covariance has leading term $3\Pi_{fh}^2/2$ with the error in (3) for $k=2$. The coefficient includes all three independent colors. This is additive accuracy in units $m^{-8}$, even for orientations and separations where $\Pi_{fh}$ vanishes.

