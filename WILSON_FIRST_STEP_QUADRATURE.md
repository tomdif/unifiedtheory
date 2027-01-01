# A finite certificate for the first Wilson curvature integral

27 December 2026 · Computer-assisted proof for review · [Integral and interpretation](WILSON_FIRST_STEP_FLUX.md) · [Strip checker](scripts/wilson_first_step_checks.py) · [Node checker](scripts/wilson_first_step_quadrature.py) · [Rational bounds](scripts/wilson_first_step_bounds.py)

## 1. Scope and reproduction

For the Laurent coefficients in [§3 of the flux calculation](WILSON_FIRST_STEP_FLUX.md#3-exact-coefficient-generation), the normalized $26^4$ trapezoidal sum in (3), with the scalar term included, lies within $10^{-5}$ of the integral including that term. This includes the numerical error in computing the sum. Both specified $\alpha$ give
$$
                       0.829013 < d_0 < 0.829035.
$$
All estimates here are in fixed dimension 49. We use the Frobenius norm, including for complex momenta. It is submultiplicative, bounds operator norm and satisfies $|\operatorname{tr}(XY)|\le\|X\|_F\|Y\|_F$.

Reproduce the proof computations from the repository root using Python with NumPy, SciPy and python-flint, and a C++17 compiler on little-endian IEEE binary64. Leave assertions enabled. The first command below runs the coefficient generator and a diagnostic in two gauges. The next two run the proof checks and write their summaries, which the last command uses.

~~~sh
python3 -B scripts/wilson_first_step_flux.py --write
python3 -B scripts/wilson_first_step_checks.py --jobs 5 --write
python3 -B scripts/wilson_first_step_quadrature.py --jobs 6 --write
python3 -B scripts/wilson_first_step_bounds.py --write
~~~

The FFT proposes integer coefficients and the Cholesky factorization proposes an approximate inverse. Accuracy of these proposals is checked afterwards. The proof relies on the stated arithmetic model, implementations and coefficient derivation. It is not a formal verification of compiled code. Saved summaries give the [strip sums](data/wilson_first_step_checks.json), [grid sums](data/wilson_first_step_quadrature.json) and [scalar errors](data/wilson_first_step_bounds.json). They do not replace running the checks.

## 2. An inverse on four separate strips

Write $\rho=9/2$. For a Laurent matrix $P$ put
$$
 W(P)=\max_{j=0,\ldots,3,\;\sigma=\pm1}
        \sum_d \rho^{\sigma d_j}\|P_d\|_F .
$$
It bounds the norm when **one** momentum has imaginary part in $[-\log\rho,\log\rho]$ and all others are real. This follows by convexity between the endpoints. It also has $W(P^*)=W(P)$, with star meaning reflection of coefficients and adjoint. We require no simultaneous complex shift.

Start with $\alpha=12$. Write $D=3072$, so $D H,D H_1,D H_2,D T_0$ have integer Laurent coefficients. Propose $B$ of support $[-6,6]^4$ by sampling the inverse at the $13^4$ grid, Fourier inverting, taking the reflected symmetric part and rounding to multiples of $1/S$, $S=2^{44}$. In particular $B^*=B$. [The integer checker](scripts/wilson_first_step_strips.cpp) computes **ordinary convolution**, including the entire outer shell $[-7,7]^4$. It checks reflection exactly. At each output location it returns the sum of squares of the integer entries for each of
$$
 S B,\qquad DS(HB-I),\qquad DS H_1 B,\qquad DS H_2 B,\qquad DS T_0 B .
$$
A row absolute sum times the maximal proposed integer entry, with $DS$ added for the residual, bounds all intermediate absolute sums by less than $2^{63}$. The code checks this before multiplication. Squares and sums use checked unsigned 128-bit arithmetic. Python rounds the square roots **up** by integer square root and groups them by each displacement coordinate. The exact weighted comparisons, after dividing by the corresponding factors, give

| Polynomial | Upper bound on $W$ |
|---|---:|
| $B$ | 60 |
| $I-BH$ | 0.270 |
| $B H_1$ | 210 |
| $B H_2$ | 211 |
| $B T_0$ | 517 |

The order of the factors is reversed here using star. $H,H_2$ are self-adjoint Laurent matrices, $H_1,T_0$ are anti-self-adjoint. The indexing in the convolution uses digits $x_i+7$ for the output and $d_i+1$ for a shift. Their difference is $x_i-d_i+6$, exactly the input index if in $[0,12]$.

For a Laurent matrix set $L(P)=\|\sum_d |P_d|\|_F$, taking entrywise absolute values. Each has support in $[-1,1]^4$, so $L(P)$ times $\rho$ bounds its norm on any of the strips. [The table generator](scripts/wilson_first_step_quadrature.py) checks by integer arithmetic the following strict upper bounds on $L$.

| Part | $H$ | $T_0$ | $T_1$ | $T_2$ | $C$ | $N$ | $H_1$ | $H_2$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Full at 12 | 59 | 42 | 35 | 51 | 60 | 28 | 14 | 14 |
| Pin portion at 12 | 19 | 29 | 18 | 30 | 58 | 20 | 10 | 10 |

The second precision multiplies only the pin portion by $1+\delta=\sqrt{641601/641600}$, $0<\delta<10^{-6}$. Thus throughout each strip, for either precision,
$$
 \|I-BH\|_F < 0.270+60\cdot10^{-6}\rho\,19 < 0.276 .
$$
This proves invertibility and gives $G=(BH)^{-1}B$. Using the sharper preceding expression in the denominator and adding the analogous pin changes in the numerator gives
$$
 \|G\|_F<83,\qquad
 \max(\|G H_1\|_F,\|G H_2\|_F)<293,\qquad \|X\|_F<715.
$$
For example the second numerator is bounded by $211+60\cdot10^{-6}\rho\,10$.

## 3. Analytic quadrature

The integrand of (3) before scalar subtraction is periodic and holomorphic in each of the four strips with the other variables real. No adjoint of a complex argument is used in its extension. Bound the norms of $Y,Z$ respectively by
$$
 w=83\cdot36\rho+293\cdot715,\qquad
 f=83\cdot52\rho/2+293w+293\cdot715/2 .
$$
Hence a uniform modulus bound on the integrand is
$$
 M=\big(2\cdot715 f+w^2+83\rho(61+29/2)\big)/16 < 11\cdot10^9 .
$$
For one coordinate the Fourier coefficients of order $l$ are bounded by $M\rho^{-|l|}$ by contour shift. A normalized trapezoid, unlike the integral, retains nonzero multiples of the grid size $q$. Summing their bounds and replacing the four integrations successively by positive averages gives total error at most
$$
                    \frac{8\cdot11\cdot10^9}{(9/2)^{26}-1}<10^{-6}.
$$

## 4. Arithmetic at the real nodes

[The node loop](scripts/wilson_first_step_nodes.cpp) is compiled without contraction or reassociation. Use round-to-nearest binary64 with $u=2^{-53}$ and $\gamma_m=mu/(1-mu)$. The bound for a sum of products with at most $m$ roundings on each path is $\gamma_m$ times the sum of absolute products, by expanding the factors $1+\epsilon$ with $|\epsilon|\le u$. Underflow can always be treated by adding $2^{-1022}$ to each scalar roundoff bound. For the verified operations below even $10^5$ such additive errors times $10^5$ are below $10^{-290}$ per expression. The estimates round the error coefficients up with spare margin. For the inverse proposal itself only finiteness, a size check and the subsequent residual are used.

**Symbols.** Roots for the grid are computed by 160-bit Arb. Each returned binary64 real or imaginary part differs by less than $2^{-52}$ from the respective exact component. For $\delta$ the code takes the lower endpoint of an integer-square-root bracket of width $10^{-25}$. Each real Laurent coefficient at this endpoint is rounded with relative error at most $2^{-52}$, checked by its integer ratio. The root has complex error less than $3u$. Each matrix entry sums at most 81 scalar multiples of roots. Consequently its error is bounded by $1.3\cdot10^{-14}$ times the sum of coefficient magnitudes plus the bracket error on the pin portion. This uses $(1+\gamma_{83})(1+3u)(1+10u)<1+1.3\cdot10^{-14}$. With the $L$ table this gives **absolute Frobenius error $h=10^{-12}$** for each symbol.

**Matrix products.** Each component of an inner product in the supplied loop uses at most 51 roundings on any path. For the pair of components, each component's absolute product sum is bounded by $\sum_k|a_{ik}||b_{kj}|$ by the two-dimensional Cauchy inequality. Thus the matrix error is bounded using $\sqrt{2}\gamma_{51}<m=2\cdot10^{-14}$ times the product of the two Frobenius norm caps. All norm tests sum squares of at most 4,802 components, allowing a relative margin $10^{-6}$ in the squared caps. Nonfinite values fail.

The following caps on **computed** quantities are checked at every represented grid point. A hat denotes a computed operand. The computed residual and the auxiliary product include product rounding.

| Quantity | Cap |
|---|---:|
| $\widehat H,\widehat T_0,\widehat T_1,\widehat T_2$ | $54,36,36,45$ |
| $\widehat C,\widehat N,\widehat H_1,\widehat H_2$ | $50,25,12,12$ |
| $\widehat G$ | $14$ |
| computed $\widehat G\widehat H-I$ | $2\cdot10^{-12}$ |
| computed $\widehat G\widehat H_1$ | $20$ |
| $\widehat X,\widehat Y,\widehat Z$ | $54,54,45$ |

Put $E=\widehat G H-I$ using the exact symbol. Then
$$
 \|E\|_F\le 2.001\cdot10^{-12}+m\,14\cdot54+14 h<e=3.2\cdot10^{-11}.
$$
The subtraction of the identity is included in the first allowance. Therefore $G=(I+E)^{-1}\widehat G$, $\|G\|_F<14.1$, $\|\widehat G-G\|_F\le14e/(1-e)$ and
$$
 \|GH_1\|_F\le(20+m\,14\cdot12+14h)/(1-e)<21,\qquad \|GH_2\|_F/2<85.
$$
The latter bound uses $\|H_2\|_F\le12+h$ directly.

**Three recursions.** Denote the successive absolute errors by $d_X,d_Y,d_Z$. To bound each multiplication by $\widehat G$ use the identity
$$
  (I+E)(\widehat X-X)= E\widehat X+\widehat X-\widehat G T_0,
$$
and likewise for $Y$ or $Z$ with their right sides. For a right side involving a previous iterate first use the computed iterate with exact symbols, then propagate its error by $GH_1$ or $GH_2/2$. In detail,
$$
 d_X\le\frac{54 e+m\,14\cdot36+14 h}{1-e}<1.8\cdot10^{-9}.
$$
The computed right side $\widehat H_1\widehat X-\widehat T_1$ has norm below 685 and differs from $H_1\widehat X-T_1$ by at most $p=m\,12\cdot54+10^{-12}+55h$. The right side of the last recursion has norm below 996 and error at most $j=1.5m\,12\cdot54+10^{-12}+82h$ at the computed iterates. The $10^{-12}$ terms cover addition rounding in each expression by the indicated norm caps. Hence
$$
 \begin{aligned}
 d_Y&\le21d_X+\frac{54 e+m\,14\cdot685+14 p}{1-e}<4.1\cdot10^{-8},\\
 d_Z&\le21d_Y+85d_X+\frac{45 e+m\,14\cdot996+14 j}{1-e}<1.1\cdot10^{-6}.
 \end{aligned}
$$
These estimates avoid multiplying the previous error by the large product of separate norm bounds for $G$ and $H_1$.

**Traces and summation.** The real trace expressions have rounding error below $10^{-7}$ in total before division by 16, by the same inner-product estimate using $\gamma_{5000}$ and the caps. Only real parts are needed. All Laurent coefficients are real, so opposite momenta give conjugate results. The code takes exactly one representative with multiplicity one or two, checking the final count. It rounds each of the three contributions before division by 16 to the nearest multiple of $2^{-26}$. The signed integer sum is safe since every absolute term is checked below $10^4$ and $32^4\,10^4\,2^{26}<2^{63}$. Thus each normalized node has error at most
$$
 \frac{2(45d_X+55d_Z)+109d_Y+64\cdot14e/(1-e)+22h+
              10^{-7}+3\cdot2^{-27}}{16}<9\cdot10^{-6}.
$$
Here $55$ bounds the exact norm of $X$ and $109$ bounds the sum of the two norms for $Y$. This error also bounds the average.

## 5. Final comparison

The signed integer totals divided by $16\cdot26^4\cdot2^{26}$, with $3/3208$ subtracted, lie strictly between $0.829023$ and $0.829025$ in both runs. [Exact scalar comparison](scripts/wilson_first_step_bounds.py) adds the node and quadrature errors. The [resulting bounds](data/wilson_first_step_bounds.json) imply the displayed interval in §1.

