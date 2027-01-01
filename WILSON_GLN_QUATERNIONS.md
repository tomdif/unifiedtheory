# Reusing the unit-quaternion characters in constantterm/gln

29 December 2026 · Standalone Lean calculation · [Replay](scripts/gln/check.py) · [Wilson results](WILSON_MASS_GAP_PROGRESS.md)

## 1. What transfers

At [revision 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), the useful input is the theory of the compact group of unit quaternions. We use [Haar probability](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/QuaternionForms/Position/UnitQuaternions/Haar.lean), [characters](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/QuaternionForms/Position/UnitQuaternions/Char.lean) and [Casimir orthogonality and convolution](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/QuaternionForms/Position/UnitQuaternions/Casimir.lean#L97-L123). The direct theorem used for translations is `integral_spinChar_conv`. The source labels the character by the nonnegative integer $n$, dimension $n+1$, physical spin $n/2$. Its generators in `HasSpin` have Casimir $(n/2)(n/2+1)$. The unit round sphere convention in our Wilson notes uses $n(n+2)$.

A separate [arithmetic gap definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/SteinbergForms/ArithmeticGroups/SpectralGap.lean#L12-L23) asks for a finite set of right translations on a quotient, one of which decorrelates two bounded tests. Its groups, measure, translations and quantifiers are different from the ones in the vacuum Hamiltonian problem. No use of this arithmetic gap is made below. This is a review of one import closure, not an audit of all the claims in that repository.

## 2. The Wilson operator

Write $dq$ for Haar probability, $x(q)=\operatorname{Re}q$, $\chi_n$ for the character and define
$$
 w_n(b)=\int e^{b x(q)}\frac{\chi_n(q)}{n+1}\,dq,\qquad
 \lambda_n(b)=w_n(b)/w_0(b),\qquad
 (T_b f)(p)=\frac1{w_0(b)}\int e^{b x(q)} f(pq)\,dq .
$$
For $b>0$ the checked conclusions include
$$
\begin{split}
  & T_b\chi_n=\lambda_n\chi_n,\qquad
       0<\lambda_n\le\lambda_1^n,\qquad
       \frac{3}{2b+3}\le 1-\lambda_1\le\frac{4}{b+4},\\
  &(b+n+1)\lambda_{n+1}\le b\lambda_n,\qquad
       2(n+2)\lambda_{n+1}\le b\lambda_n .
\end{split}                                                        \tag{1}
$$
At $b=0$ only the vacuum coefficient is one, the others are zero. For **every continuous real** $f$ with Haar mean zero,
$$
           0\le\int f T_b f\le \lambda_1\int f^2 .
                                                                    \tag{2}
$$
Equality on the right is attained by $\chi_1$, which has squared norm one. In particular (2) is not restricted to conjugation-invariant tests. The extension from these continuous tests to real $L^2$ follows by density and boundedness of the integral kernel on the compact group. This last extension is a mathematical observation beyond the Lean statement.

Let $E_n=n(n+2)/2$. For every $n$ and $b>0$ the checked kinetic estimate is
$$
   |b(1-\lambda_n)-E_n|\le (28+E_n^2)/b,\qquad
              \lim_{b\to\infty} b(1-\lambda_n)=E_n
                    \quad\text{for fixed }n .                       \tag{3}
$$
Thus the relative error also goes to zero uniformly for $1\le n\le N(b)$ if $N(b)=o(\sqrt b)$. For the one-link operator the sharp gap shrinks as $3/(2b)$ in lattice units.

## 3. Main proof steps

[Polynomial moments](scripts/gln/WilsonPowerMoments.lean) and [the quaternion transfer](scripts/gln/WilsonQuaternionTransfer.lean) give (1) directly for the exponential density. For $a_{kn}=\int x^k\chi_n/(n+1)$, the three-term recurrence for characters implies
$$
             (k+1)(a_{kn}-a_{k,n+2})=2(n+2)a_{k+1,n+1}.
$$
Integrate the exponential by a dominated series to get $b(w_n-w_{n+2})=2(n+2)w_{n+1}$. The translated identity follows from the character convolution at degree zero and the same polynomial induction. No Bessel inequality is assumed.

[The recurrence proof](scripts/gln/WilsonSpinRecurrence.lean) uses $D_n=w_{n+1}^2-w_n w_{n+2}$. The recurrence gives $b(D_n+D_{n+1})=2w_{n+1}w_{n+2}$, hence $D_n\ge D_{n+2}$. Nonnegativity and boundedness of the $w_n$ together with the recurrence imply $D_n\to0$. The Turán inequality follows. For the first spin one uses $5w_0-8w_1+3w_2=4\int e^{bx}(1-x)^2\,dq$. [The kinetic estimate](scripts/gln/WilsonKineticLimit.lean) bounds the square by the third-degree moment identity and an exponentially suppressed cap at $x<-1/2$, then uses the two-step recurrence.

[The full quadratic-form proof](scripts/gln/WilsonSingleLinkGap.lean) uses $Y(q)=\int f(p) f(pq)\,dp$. Every $\int\chi_n Y$ is nonnegative, by the character convolution as a projection square. A continuous real function with all these Fourier readings nonnegative has nonnegative value at identity. To prove this, test against the normalized powers $(1+x)^k$, use the positive character recurrence and then concentration at the identity. Apply this principle to $T_bY$ and $\lambda_1Y-T_bY$. For the latter the constant coefficient vanishes by centering. This gives (2) and avoids assuming completeness of the characters for arbitrary noncentral functions.

## 4. Use inside the interacting lattice

Take a path or loop and select $\ell$ links occurring once each with no two on a common plaquette. Condition on all remaining links. In four dimensions each selected link then has an independent density proportional to $\exp(\langle h_i,U_i\rangle)$ on the unit sphere in $\mathbb R^4$, with $|h_i|\le6b$ from its six staples. Reversing a link and absorbing adjacent fixed factors act orthogonally on that sphere. Hence the integral is an ordered product of the form $p\,x_1 q_1\cdots x_\ell q_\ell$ with fixed unit centers $x_i$, where the $q_i$ have the central densities above of concentrations $t_i=|h_i|$. At zero concentration choose any center.

[Conditional path integration](scripts/gln/WilsonConditionalPath.lean) checks the iterated integral identity and, for $n\ge1$, the bound
$$
 \left|\mathbb E\!\left[\frac{\chi_n(U_\gamma)}{n+1}\,\middle|\,\text{remaining links}\right]\right|
 = \frac{|\chi_n(p x_1\cdots x_\ell)|}{n+1}\prod_{i=1}^\ell\lambda_n(t_i)
 \le \left(\frac{12 b}{12 b+n(n+1)+1}\right)^\ell .              \tag{4}
$$
The reduction of a lattice conditional density to that integral is the elementary staple argument above. The Lean theorem starts with the ordered list of fields. In particular (4) gives a bound even when all the remaining links are adversarially fixed. Compare [the sharper asymptotic perimeter argument](WILSON_PERIMETER_HEAT.md), which uses more of the joint law.

For a spatial cut the ordinary interacting transfer contains the spatial half-weights $M$ on the two sides of the kinetic product, followed by gauge projection. The Perron normalization and the excited eigenvalues of $M T_b^{\otimes E} M$ change together. Equations (1)–(4) supply neither their uniform ratio nor its scaling in physical units. A perimeter estimate for a single holonomy also leaves the correlations of separated gauge-invariant loops undetermined.

## 5. Replay

The [replay script](scripts/gln/check.py) deliberately keeps the newer Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` separate from the main project's Lean 4.28.0 workspace. Supply a local Git checkout at `9924a353b78b2920c20fdf585ae0e302d6206451` and matching, trusted prebuilt Mathlib packages. An existing sparse checkout suffices if it contains the 33 source files and the two project metadata files used by the script. With Elan available, run

```sh
python3 scripts/gln/check.py --source /path/to/gln --packages /path/to/.lake/packages
```

The 29 December replay passed all 39 source files and all 14 requested axiom reports. The script checks the source blobs against the pinned revision and checks package revisions. It compiles the 33 imported source files and six Wilson files into a temporary tree. It requires the reported dependencies of 14 named conclusions to be exactly `propext`, `Classical.choice` and `Quot.sound`. It trusts the installed Lean executable and prebuilt Mathlib and dependencies. It does not run the upstream lakefile or change this project's toolchain.

