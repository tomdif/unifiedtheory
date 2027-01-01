# Exact lower bounds on the response of a Wilson star

22 December 2026 · [Wave 13 numerical search](mass_gap_swarm_20261221/route_f_formal_comp/WAVE13_SV_EVEN_STAR_MC_LAB.md) · [Exact replay](scripts/wilson_star_obstruction.py) · [Record](data/wilson_star_obstruction.json) · [Arbitrary finite blocks](WILSON_BLOCK_OBSTRUCTION.md) · [A positive lattice estimate](WILSON_COLUMN_RETURNS.md)

## 1. What fails

Consider the $SU(2)$ Wilson conditional update at a single even vertex with bare weight $\exp(b\,\operatorname{Tr} U_\square/2)$. Write $A$ for the worst local $W_2$ ratio in the full pair metric of [the block note](WILSON_BLOCK_OBSTRUCTION.md). At each exterior let $\lambda_1$ be the first positive Poincaré eigenvalue of the Gibbs law on the star modulo simultaneous right multiplication, with the metric induced by all 24 pairs.

Combining the exact tests with the [six-input inequality](WILSON_BLOCK_OBSTRUCTION.md) shows **$A>1$ for all $b\ge0.759$**. For every $b\ge0.55$ some exterior has $\lambda_1<b$. The tests are one-sided. They do not locate the first crossings. Failure of either sufficient condition for decay says nothing directly about the transfer gap.

| Sign pattern | $b$ | Local ratio greater than | $\lambda_1$ less than |
|---|---:|---:|---:|
| Five groups, Wave 13 double well | $0.76$ | $1.00466$ | $0.46693$ |
| Five groups, Wave 13 double well | $0.82$ | $1.15201$ | $0.44722$ |
| Four groups | $0.82$ | $1.08503$ | $0.48808$ |
| Four groups | $2.5$ | $4.7$ | $0.44$ |
| Four groups | $3.56$ | $6$ | $3.56$ |

The five-group certificate covers $[0.55,0.83]$ for the eigenvalue and $[0.759,0.83]$ for transport. The four-group one covers $[0.79,3.56]$ for both. From $3.551$ onward use (1) of the block note. This last step excludes even the hypothesis $\lambda_1\ge b$ at every exterior. Indeed a unit input velocity gives the score $b$ times a centered linear test on the pair coordinates with gradient norm at most one before multiplication by $b$. Cauchy and two Poincaré bounds give $|D\mu f|\le(b/\lambda_1)\sqrt{\mu\Gamma(f)}$. For functions of a single output pair, projection costs $\sqrt{7/24}$, hence (2) of the block note would hold with $c^2=7/24$, which its proof contradicts.

## 2. Two explicit tests

Write $U_a$ for the eight unit quaternion spokes, ordered in four consecutive opposite pairs. Group the spokes into consecutive sets of sizes given below and put $R_i=\sum_{a\in i} U_a$. Indices start at zero. All group pairs are contacts except the pair of two singleton groups. For every contact $ij$ choose the exterior sign $\sigma_{ij}=+1$ except for those listed. This is realizable because the 24 faces have distinct opposite stars. Put
$$
 S=\sum_{i<j}\sigma_{ij}\, R_i\cdot R_j,\qquad
 F=\sum_{i<j} f_{ij}\langle I,R_i\bar R_j\rangle,\qquad
 H=\sum_{i<j} h_{ij}\langle I,R_i\bar R_j\rangle ,
$$
where $I$ is a fixed imaginary unit, and $\sigma_{34}=h_{34}=0$ in the five-group case. Coefficients above the diagonal are given in lexicographic order.

| Sizes | Negative contacts | $f$ | $h$ |
|---|---|---|---|
| $(2,2,2,1,1)$ | $02,03$ | $(10,10,9,9,8,9,-2,2,-9,-4)$ | as $f$ with last entry zero |
| $(2,2,2,2)$ | $01$ | $(4,3,3,-3,-3,0)$ | $f$ |

The first sign configuration is Gemini's six flipped edges. Move each exterior contact along $\sigma_{ij}\cos(h_{ij}t)+I\sin(h_{ij}t)$. The squared input speed $h_*^2=\sum |i||j| h_{ij}^2$ is 1720 or 208, with $|i|$ the group size. The score is $bH$. Both $F$ and $H$ have zero mean by conjugation. Let $Z,C,V,D$ be the integrals of $1,FH,F^2,\Gamma(F)$ respectively against $\exp(b S)$ times product Haar, where $\Gamma$ is squared gradient in the pair metric. The Rayleigh principle and first-order transport test give
$$
                \lambda_1\le D/V,\qquad
                A\ge b C/\sqrt{h_*^2 Z D}.                              \tag{1}
$$
For the latter, the derivative of the normalized mean of $F$ is $bC/Z$. Apply Taylor's formula on the compact embedded pair manifold to two coupled updates and bound the first-order term by Cauchy. The quadratic remainder divided by the parameter tends to zero for a finite local ratio. The opposite-pair term in $F$ is a smooth function of recorded pairs by multiplication along a two-edge path.

## 3. The gradient integral

For tangents $U_a\eta_a$ with $\eta_a$ imaginary the pair metric is $\sum_{ab}|\eta_a-\eta_b|^2$ over the 24 edges. Using $L^+$ of [the block note, §2](WILSON_BLOCK_OBSTRUCTION.md#2-six-independent-inputs-at-an-exposed-spoke), extend $f$ by skew symmetry, put $Y_i=\sum_j f_{ij}R_j$, and set $Q(X,Y)=\operatorname{Im}(\bar X I Y)$. Differentiating $F$ gives spoke gradient $Q(U_a,Y_i)$ at $a\in i$. Their sum vanishes by right invariance. For each doubleton $R=U+V$, $A'=U-V$, $Y=Y_i$, the contribution to $\Gamma$ is
$$
               |Q(R,Y)|^2/16+|Q(A',Y)|^2/12 .
$$
For the two singletons together the contribution is $(|Q_3|^2+|Q_4|^2)/8+|Q_3-Q_4|^2/48$, $Q_i=Q(R_i,Y_i)$.

Averaging the direction $I$ by simultaneous conjugation replaces $|Q(X,Y)|^2$ by $(2|X|^2|Y|^2+(X\cdot Y)^2)/3$. Given $R$, the difference $A'$ is uniform perpendicular to $R$ with squared length $4-|R|^2$, independent of the other sums. Consequently the second doubleton term under the integral becomes
$$
        (4-|R|^2)\left(7|Y|^2-(R\cdot Y)^2/|R|^2\right)/108 .
$$
The set $R=0$ is null. Multiplication by 432 gives the integer coefficients in the replay. In particular the only negative radial power to track is division by $|R|^2$ in $(R\cdot Y)^2/|R|^2$.

## 4. Exact moment computation

Use independent four-dimensional centered Gaussian vectors for the $R_i$ temporarily, with coordinate variances $x_i$. Write $X=\operatorname{diag}(x_i)$ and let $\Sigma$ be the symmetric sign matrix with zero diagonal. Multiplication by $\exp(S)$ gives the Gaussian integral $d^{-2}$ and normalized component covariance $G$, where
$$
       d=\det(1-X\Sigma),\qquad G=(1-X\Sigma)^{-1} X .
$$
The identities hold near zero and therefore as formal series. Wick contraction replaces a product of the $ij$ and $mn$ imaginary components from §2 by $4(G_{im}G_{jn}-G_{in}G_{jm})$. For $Q_i\cdot Q_j$ the replacement is
$$
          12(G_{ij}G_{Y_i Y_j}+G_{iY_j}G_{jY_i}).
$$
Indeed the three real bilinear forms defining $Q$ have symmetric traceless matrices with squared Frobenius norm four. The form in $F$ has a skew matrix of squared norm four. The remaining contractions for $|R|^2|Y|^2$ and $(R\cdot Y)^2$ have coefficients $(16,8)$ and $(4,20)$ on $(G_{RR}G_{YY},G_{RY}^2)$ respectively. This yields polynomial numerators over $d^4$. Compute the coefficients of $D_0=d^{-4}$ by the Euler derivative $d\,E D_0=-4 D_0 E d$ with $E=\sum x_i\partial_{x_i}$ and initial value one.

For a polynomial insertion of degree $2p$, monomial $x^m$ with $\sum m_i=n$ comes from $S^{n-p}/(n-p)!$. Isotropy leaves only a radial correction to each coefficient. Multiply it by
$$
             \prod_i \frac{M_i(m_i)}{2^{m_i}(m_i+1)!}.
$$
Here $M_i(l)=1$ for a singleton and $M_i(l)=\operatorname{Cat}_{l+1}$ for a doubleton, with $\operatorname{Cat}_k=\binom{2k}{k}/(k+1)$. The denominator is the corresponding Gaussian moment. For the doubleton integrate $(2+2s)^l$ against $2\sqrt{1-s^2}\,ds/\pi$ on $[-1,1]$ to obtain the stated Catalan number. For the one inverse power use $M_i(m_i-1)$ in the numerator only, retaining the polynomial degree before division. That term contains two $R_i$ factors before division. No polynomial insertion has degree above four, and each interaction contributes at most one leg in a given group. Thus $2m_i\le n+2$ suffices. These rules recover ordinary Taylor coefficients including all factorials.

## 5. Rational tail bounds and verification

Let $z_N$ denote the exact coefficient of $b^N$ in $Z$, $N$ even. For $0\le b\le B$ and a bounded insertion $T$, the tail beginning at $N$ is bounded in absolute value by
$$
             \|T\|_\infty z_N b^N/(1-24B/(N+1))
$$
when $24B<N+1$, since $|S|\le24$. Let $f_*,h_{\rm abs}$ be the sums of absolute coefficients with contact multiplicities, including the opposite term in $F$. Use insertion bounds $1,f_*h_{\rm abs},f_*^2,f_*^2/3$ in order. For the last one the norm of $L^+$ is $1/6$, and each individual pair component has squared spoke gradient at most two. The replay adds the tails in the adverse direction and bounds monomials by endpoint powers on rational subintervals, bisecting until both strict inequalities from (1) hold. All subdivisions include their endpoints.

Run `python3 -B scripts/wilson_star_obstruction.py` with SymPy installed and compare the result with the linked record. The calculation uses integer polynomial operations and exact fractions. No inferred Monte Carlo uncertainty enters the inequalities.
