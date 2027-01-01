# Interval tests for the proposed side-four and side-six crossings

23 December 2026 · Research proof for review · [Original reduction](WILSON_CORNER_CERTIFICATE.md) · [Moment program](scripts/wilson_corner_angular.py) · [Bounds](scripts/wilson_corner_intervals.py) · [Record](data/wilson_corner_intervals.json)

The [Wave 15](mass_gap_swarm_20261221/route_f_formal_comp/WAVE15_B44_W2_CHASM_LAB.md#L99) and [Wave 16](mass_gap_swarm_20261221/route_f_formal_comp/WAVE16_B64_AND_ALPHA18_SYM27_LAB.md#L26) fitted crossings do not give a uniform Wilson contraction basin. Here is a stronger version of the side-four proof. It includes both overlap multipliers and accounts for the whole box. It uses the same exterior ensemble on the remaining cut pairs, so the conclusion concerns the supremum over actual exteriors. The particular CHAMP5_EXT estimates in [the simulation note](WILSON_CORNER_RESPONSE.md) remain statistical.

## 1. Two separate questions about the proposed bridge

There is a discrepancy in the cited running couplings. These are the two-step $SU(2)$ fits on a $16^4\to8^4\to4^4$ calculation. Each pair in the last two columns is the Schwinger–Dyson and the plaquette fit.

| Source | Bare $2.20$ | Bare $2.30$ |
|---|---:|---:|
| [Wave 14, earlier map](mass_gap_swarm_20261221/route_f_formal_comp/WAVE14_8STAR_W2_AND_2STEP_RG_LAB.md#L85) | 0.92, 0.93 | 1.91, 1.70 |
| [Wave 14.5, canonical hard map](mass_gap_swarm_20261221/route_f_formal_comp/WAVE14_5_ASYMPTOTIC_SYM27_AND_MONOPOLE_SHIELD.md#L111) | 1.10, 1.02 | 1.99, 1.63 |
| [Wave 16, hard repeat](mass_gap_swarm_20261221/route_f_formal_comp/wave16_alpha18_rg_lab.log#L76) | 1.09, 1.02 | 2.00, 1.63 |
| [Wave 16, soft $\alpha=18$](mass_gap_swarm_20261221/route_f_formal_comp/wave16_alpha18_rg_lab.log#L69) | 0.77, 0.76 | 1.32, 1.30 |

The pair $0.92,1.18$ attributed in Wave 15 to canonical Wave 14.5 does not occur there. For the soft step the estimate $1.32\pm0.01$ is close to the fitted $1.3177\pm0.0077$. The latter is a crossing of a restricted sampled variational response. The theorem below rules out uniform contraction even for the ordinary Wilson reference at both quoted soft values for bare $2.30$. This says nothing adverse about the existence of a gap itself. Establishing a bound on the true blocked law, and lifting it to the original transfer in physical units, would require distinct arguments.

## 2. A sharper calculation of the single-walk term

Use exactly the signs, 28 coefficients $f$ and 18 coefficients $z$ of [§1 of the reduction](WILSON_CORNER_CERTIFICATE.md#1-a-linear-inequality-at-fixed-exterior). Center on $(L-1,0,0,L-1)$. Replace $\lambda$ there by $b\sqrt{2L-1}/(L\sqrt{205})$. Write $V_{ab}=\operatorname{Im}X_{ab}$. In the notation of that proof, express each of $Q=Q_+,Q_-,D$ as $T^{\mathsf T}M T$ with $M$ positive semidefinite depending on the eight spokes. Put $A=\operatorname{tr} M$, $v=V_{ij}$, $g=G_{ij}$ for inward $i<j$. Angular brackets here denote the isolated-star average.

Average over a uniformly rotated orthogonal pair of unit imaginary vectors $T,E$ using global conjugation. For any such quadratic form one gets the **identity**
$$
 \langle Q\rangle=\langle A\rangle/3,\qquad
 \langle Q\,m_i\cdot m_j\rangle
 =\frac{6\langle Ag^2\rangle-\langle A\rangle-2\langle v^{\mathsf T}M v\rangle}{15}. \tag{1}
$$
It follows from the fourth-moment formula in [§4 of the reduction](WILSON_CORNER_CERTIFICATE.md#4-centering-removes-the-contribution-with-only-immediate-returns). The constant term multiplies $(4\langle g^2\rangle-1)/3$. Thus the six values $M_{ij}=|\langle C_* m_i\cdot m_j\rangle|$ can be bounded much more tightly, with the centering $C_*=Q_+-Q_--D-1-\mu$ unchanged.

## 3. Two or more walks

Conditional on $E$, average $T$ in the perpendicular circle. Each $Q$ becomes $\bar Q=(A-E^{\mathsf T} ME)/2$. All factors of the spin integral involve only $E$ at fixed central spokes. Integrating $E$ gives
$$
 \mathbb E_E\bar Q^2=A^2/10+\operatorname{tr}(M^2)/30\le 2A^2/15.
$$
By the triangle inequality for centered random variables the $L^2$ norm of the corresponding $\bar C_*$ is at most
$$
       \Sigma=\sum_{Q=Q_+,Q_-,D}
         \sqrt{2\langle A^2\rangle/15-(\langle A\rangle/3)^2}.             \tag{2}
$$
The norm includes both isolated spokes and $E$. In a product containing any distinct-endpoint open walk, retain one such factor $m_i\cdot O m_j$, bound all others by one and apply Cauchy–Schwarz. The second moment of the retained factor is at most
$$
 \eta^2=\max_{i<j}\max(x_{ij},(1-x_{ij})/2),\qquad
 x_{ij}=\frac{32\langle g^4\rangle-24\langle g^2\rangle+7}{15}.            \tag{3}
$$
Indeed $x_{ij}$ is the second moment of $m_i\cdot m_j=2g^2-1+2(E\cdot v)^2$. By a common right rotation of the spokes, at fixed dot product $x$ the pair has uniform orientation. Given the first vector $a$, the second is $x a$ plus an independent uniform perpendicular direction times $\sqrt{1-x^2}$. The conditional second moment in question is $x^2 c^2+(1-x^2)(1-c^2)/2$, $c=a\cdot Oa$. The law of $a$ does not depend on $x$, proving (3).

Let $D_s$ be the intensity bound for self walks longer than two and $J$ that for **one** specified distinct pair, common to all six by symmetry. Use $W$ for immediate self returns as before. In the multiple-walk class with only longer self walks use $\Sigma$ alone. In the remaining class with a distinct pair use $\Sigma\eta$. The new inequality after division by the lower normalization is
$$
\boxed{\begin{aligned}
 \theta^2&\ge 1+\mu-B_1-B_2,\\
 B_1&=e^{W+36\gamma}\,J\sum_{i<j}M_{ij},\\
 B_2&=e^{W+36\gamma}\,\Sigma
 \big[e^{D_s}-1-D_s+\eta(e^{D_s+6J}-e^{D_s}-6J)\big].
\end{aligned}}                                                         \tag{4}
$$
The exponential differences in this expression are sums of nonnegative monomials. Upper bounds for each intensity suffice. The centering and all cancellations precede the absolute walk estimate. The connected expansion, loop attachments and common-right-rotation argument of [§§2–4](WILSON_CORNER_CERTIFICATE.md#2-reduction-to-a-spin-integral-with-four-prescribed-spins) apply verbatim with $b^2/2$ replacing $18/25$ in the circle kernel.

## 4. Tensor calculation with integer coefficients

For $Q_\pm$ use the rank-one outer product of $\sum (f_{ab}\pm14z_{ab})V_{ab}$ scaled by $\lambda/2800$. For $D$ sum over ordered pairs $ab,cd$ with coefficient
$$
    f_{ab}f_{cd}(K_{ac}-K_{ad}-K_{bc}+K_{bd})/480000.
$$
Use the following matrix for each term, taking its symmetric part,
$$
  (G_{ac}G_{bd}-V_{ac}\cdot V_{bd})1+
  V_{ac}V_{bd}^{\mathsf T}+V_{bd}V_{ac}^{\mathsf T}
  -V_{ab}V_{cd}^{\mathsf T}.
$$
To derive it, contract the full four-dimensional quaternion derivatives before removing the real input direction. The product acts on $q$ by $X_{ac}qX_{bd}^\dagger$. On imaginary inputs and outputs its symmetric part gives the first three terms. Removal of the real input gives the last term. The pair order in the sum symmetrizes that term.

In any product replace $V_{ab}\cdot V_{cd}$ by $G_{ac}G_{bd}-G_{ad}G_{bc}$ plus an oriented four-volume of the four spokes with a common orientation convention. This follows by expanding the quaternion products. Odd powers of the oriented volume vanish by reflection of the four-dimensional frame. Products of two such volumes become determinants of the mixed $4$ by $4$ Gram matrix. This reduces the 55 quantities (three traces, their three squares, six trace-times-$g^2$ and six projections per form, six $g^2$, six $g^4$, and the normalization) to integer Gram polynomials of at most four factors, prior to their scalar multipliers. The [independent identity check](scripts/check_wilson_corner_tensors.py) evaluates 288 identities on integer quaternions of length 11, including reflections and direct spoke derivatives.

Apply [the inward contractions and angular rule](WILSON_CORNER_CERTIFICATE.md#5-the-finite-integration). The trace squares have degree at most four per outward spin, so start their Chebyshev tail at $2n-4$. All other moments allow $2n-2$. The field bound is $6b$ and the ratio in that calculation uses $u=3b$. For the trace bounds use the coefficient absolute sums squared times the positive scale for $Q_\pm$, and $3(\sum|f|)^2/30000$ for $D$. The latter follows from the inverse metric bound $1/6$ and the norm $\sqrt2$ of a pair differential. The projection $v^{\mathsf T}M v$ is bounded by the trace. All scalar polynomial bounds survive orthogonal averaging. The integer kernel uses $0<b<4/3$, so the exponential argument has modulus below eight and each radial argument is below sixteen. Replacing 3.5 by 4 in the radial tail bound still costs less than one unit of $2^{-50}$.


## 5. Controlling a whole interval

### The boundary graph

For an interval $[a,d]$ choose $t,\gamma,s_0,R$ at $d$, as in the program. These choices work down to $a$. To check this, write $z=b^2/8$, $f(z)=\sum_{k\ge0}z^k/(k!)^2$, $h(z)=zf'(z)/f(z)$. The coefficient of the linear term in $K_b$ is $h(z)$, increasing by the variance formula for this generating function. The higher coefficients use the upper estimate $z^k/(k!)^2$ checked at $d$.

Also $h$ is concave. The differential equation $zf''+f'=f$ gives $h'=1-h^2/z$ and $h''=(h/z)(h/z-2h')$. The function $2zh'-h=2z-2h^2-h$ is positive near zero. At any positive zero its derivative would be $1/(2h+1)>0$, ruling out the first zero. Therefore for uniform $u$ on $[-1,1]$ the derivative of $\mathbb E\log K_b(u)$ with respect to $\log z$ is $\mathbb E h(z(1+u))-h(z)\le0$. An interval check of the lower Riemann sum at $d$ suffices.

For sides four and six, respectively, the graph remaining after excluding the selected star has 368 and 1376 unmarked vertices, 1326 and 4734 edges including those to marks. The unmarked adjacency $B$ satisfies $\|B^2\|_\infty\le72$ by enumeration, improving the tail in [the original calculation](WILSON_CORNER_CERTIFICATE.md#6-results-and-reproduction). For $x=Rt$ after powers 0 through 79 the row tail is bounded by $(1+12x)(72x^2)^{40}/(1-72x^2)$. In particular the proof does not require $12x<1$ in this version. The program verifies the coordinate permutations fixing the corner on every edge, then computes diagonal returns for the 32 or 98 orbit representatives by exact integer arithmetic. All four-by-four compressed powers are checked for equal diagonal and equal off-diagonal entries. It verifies both the loop bound and $e^{12\gamma+s_0}<R$ in each case.

### The isolated-star integrals

The signed sum $S=\sum_{\rm cut}\sigma_{ab}G_{ab}$ satisfies $-9.8<S<15.2$. In fact the symmetric eight-spoke signed adjacency has spectrum strictly inside $(-49/20,19/5)$ by rational elimination, and the eight unit vectors have total squared norm eight. Thus $|S-2.7|\le12.5$.

After removing the scalar $b$ or $b^2$ in the forms involving $\lambda$, every table entry is an expectation of a fixed nonnegative function. Write $b=a+t(d-a)$, $0\le t\le1$, $m=12.5(d-a)$ and $y=(d-a)(S-2.7)$. The convex combination of raw endpoint weights, with the constant shift in $S$, divided by the raw weight at $b$ is
$$
 (1-t)e^{-ty}+t e^{(1-t)y}\in[1,\,1+t(1-t)(e^m-1-m)].
$$
The lower bound is Jensen. For the upper bound expand each exponential through the linear term and bound its remainder for $|v|\le m$ by $v^2(e^m-1-m)/m^2$. The shifted endpoint partition function ratio is between $e^{-m}$ and $e^m$. The normalized convex combination therefore has relative mass on the upper endpoint between the values of $tu/(1-t+tu)$ at $u=e^{-m},e^m$. The expectation at $b$ is within a multiplicative factor $1+t(1-t)(e^m-1-m)$ in either direction of this convex combination of normalized endpoint expectations. Restore the scalar powers of $b$ after bounding each entry. For $a=d$ use the direct table. Each interval uses 128 subintervals in $t$ with outward arithmetic, including the spaces between tabulated endpoints. This controls the entire interval without assuming monotonicity of $\theta$.

## 6. Numerical inequalities

The entries are lower bounds on the supremum coefficient in the cited test for **every** coefficient in the indicated interval. The last two columns give separate pointwise lower bounds from the same method.

| Side | Interval for $b$ | Uniform lower bound | At left | At right |
|---:|---:|---:|---:|---:|
| 4 | 1.14–1.15 | 1.02659 | 1.02774 | 1.04346 |
| 4 | 1.15–1.18 | 1.01587 | 1.04346 | 1.08979 |
| 4 | 1.18–1.20 | 1.08021 | 1.08979 | 1.11958 |
| 6 | 1.28–1.29 | 1.01093 | 1.01625 | 1.02687 |
| 6 | 1.29–1.30 | 1.01968 | 1.02687 | 1.03565 |
| 6 | 1.30–1.32 | 1.00989 | 1.03565 | 1.05278 |
| 6 | 1.32–1.33 | 1.04077 | 1.05278 | 1.05692 |

In particular the side-six interval includes the full quoted one-standard-error range about 1.32. No assertion is made that every larger coupling violates the test.

For a full replay, run the following commands from the root. Leave assertions enabled.

~~~sh
python3 -B scripts/check_wilson_corner_tensors.py
python3 -B scripts/wilson_corner_angular.py --L 4 --beta 1.20 --describe
dir=$(mktemp -d)
for b in 114 115 118 120 128 129 130 132 133
do
  L=4
  if [ "$b" -ge 128 ]; then L=6; fi
  python3 -B scripts/wilson_corner_angular.py --size 11 --L "$L" --beta "$b/100" > "$dir/L${L}_b$b.json"
done
python3 -B scripts/wilson_corner_intervals.py "$dir"/*.json
python3 -B scripts/wilson_corner_intervals.py --bits 256 "$dir"/*.json
~~~

The identity check and the equality test in the second command are implementation checks. The second compares all 28 symbolic systems from the original side-four proof with the new elimination order. The single-grid last stage with no file arguments reads the nine saved order-11 moment files. The [192-bit](data/wilson_corner_intervals.json) and [256-bit](data/wilson_corner_intervals_256.json) replays give identical reported score intervals. A few intermediate rounded bounds differ by one part in $10^9$. The score intervals enclose the numerical **lower-bound expression**, not the actual optimal transport coefficient. A second grid used order 10 and 256 bits at $1.15,1.18,1.20,1.30,1.32$. All 275 normalized intervals overlap the order-11 counterparts. Its [own bound](data/wilson_corner_intervals_check.json) also exceeds one on both retained ranges. The programs use integer calculations and Arb enclosures. They do not formalize the proof in Lean.

