# A finite calculation with an error bound for the Wilson ratio

1 January 2027, New York · Analytic argument for review · [Lean selection lemma](external/yang_mills/ThreeReadings/WilsonPaceSampling.lean) · [Physical criterion](WILSON_PACE.md) · [Exact small tests](scripts/check_wilson_row_cutoff.py) · [Test output](data/wilson_row_cutoff.json)

**Result.** For the defining $SU(2)$ Wilson law one can certify both partition functions in the [rectangle test](WILSON_PACE.md#1-the-hypothesis-and-the-exact-rate) using exact rational contractions of short rings and a selected finite matrix. An observed error on just two blocks controls every longer time, including nonmultiples of the block length. The construction below needs no physical gap. Its cost can still be prohibitive.

For each qualifying pair the new numerical target is a ratio of **at least $0.9496$** between two rational outputs. A proof of this inequality along the actual retained sequence remains open. The Lean proofs cover the abstract selection and scalar error inequalities and the downstream gap implication. The operator, Haar, complexity and trajectory arguments in this note are separate.

See also the [small-clock obstruction](WILSON_TWISTED_CLOCK.md) and [earlier neutral-sector construction](WILSON_NEUTRAL_EXTENSION.md), which treats eigenvalues in a specified sector. Here the target is the ratio of the two full traces.

## 1. A polynomial transfer at the full coefficient

Fix a spatial torus of side $L\ge 3$, $S=L^3$, with normalized Haar on positive links and all sectors included. At $t$ time ticks denote the defining Wilson partition by $Z_b(t)$ with factors $e^{-b(1-\operatorname{Re} U_f)}$, $b\ge0$. Here $\operatorname{Re}$ is the real component of a unit quaternion. Use the actual coefficient multiplying this price, including any conversion of trace convention. For the rectangle take $L=4m$ and $t=2m,4m$.

Fix $0<\tau\le10^{-5}$, rational, and an upper clock $t_*$. Use a rational $b'\ge b$ with $12 S t_*(b'-b)\le\tau$. This requires a certified enclosure if $b$ is not rational. The price is in $[0,2]$ and there are $6St$ faces, so the coefficient change costs at most a fraction $\tau$ from below. Put
$$
 P_M(z)=\sum_{j=0}^M\frac{[b'(1+z)]^j}{j!},
 \qquad M+1\ge\lceil 4b'\rceil+\left\lceil\log_2(6St_*/\tau)\right\rceil .
$$
For $-1\le z\le1$, the relative error in $e^{-2b'}P_M(z)$ is a Poisson upper tail at mean $b'(1+z)$. Markov applied to $2^N$ bounds it by $e^{2b'}2^{-M-1}\le 2^{4b'-M-1}$. All errors have the same sign. Drop the common scalar per tick $c^{-1}=e^{-12b'S}$. The polynomial transfer $T$ then satisfies, for $1\le t\le t_*$,
$$
          (1-\tau)^2 c^t Z_b(t)\le \operatorname{Tr} T^t
                                      \le c^t Z_b(t).                 \tag{1}
$$
No coefficient variation is required for rational $b$.

For clarity, let $\rho$ be the product of spatial $P_M$ factors on a slice, $a=\sqrt\rho$, and $\Pi$ the projection obtained by integrating vertex gauge rotations. On one link $P_M(x\cdot y)$ is a sum of positive multiples of $x^\alpha y^\alpha$ by the multinomial theorem. Consequently the product kernel $K$ over all spatial links is positive semidefinite. It commutes with simultaneous vertex gauge rotations of both arguments. Integrating the temporal links inserts precisely this gauge average between slices, as in the [ordinary row construction](WILSON_CYLINDER_ROW.md). Thus
$$
       T=a\Pi K\Pi a=\sum_i c_i |v_i\rangle\langle v_i|,
       \qquad v_i=a\Pi m_i,\quad c_i>0 ,
$$
where $m_i$ are products of real coordinate monomials. Repeated copies of a slice pair the two square roots into $\rho$. Every required inner product is rational. On a single quaternion the Haar integral of an odd coordinate power times even powers of the others vanishes, and in general any odd exponent gives zero. For even exponents $2j_i$, $J=\sum j_i$, it is
$$
              \frac{\prod_{i=1}^4(2j_i-1)!!}{\prod_{q=0}^{J-1}(4+2q)} .
$$
This follows by writing a four-dimensional standard normal as an independent radius and uniform direction. The conventions are $(-1)!!=1$ and an empty product equals one.

## 2. A short block and a variance bound

Choose any **odd** integer $s$ with $2s\le t_*$. Insert the monomial expansion only on the middle tick of the block. With $D_s=\operatorname{Tr}T^s$ put
$$
  A=T^s=\sum_i c_i |u_i\rangle\langle u_i|,\quad
  u_i=T^{(s-1)/2}v_i,\qquad H=A/D_s=\sum_i p_i P_i ,
$$
where $P_i=|u_i\rangle\langle u_i|/\langle u_i,u_i\rangle$ and
$p_i=c_i\langle u_i,u_i\rangle/D_s$. Omit zero terms. The weights are positive and sum to one. Define the computable number
$$
          B=\frac{D_s^2}{\operatorname{Tr}T^{2s}}
            =\frac{1}{\|H\|_{\rm HS}^2}\ge1 .
$$

Start at $E_0=0$. Given $E_j=\sum_{a=1}^j P_{i_a}-jH$, choose an index $i$ with
$$
           \langle E_j-H,P_i\rangle_{\rm HS}
                         \le\langle E_j-H,H\rangle_{\rm HS} .
$$
Such an index exists by averaging. The new squared error is at most $\|E_j\|_{\rm HS}^2+1-1/B$, by expanding $\|E_j-H+P_i\|_{\rm HS}^2$. This is [pace_select, pace_discrepancy and pace_sample](external/yang_mills/ThreeReadings/WilsonPaceSampling.lean) on the real Hilbert space of symmetric matrices. In particular the estimate becomes exact in the rank-one case.

There is no need to enumerate all product monomials. For a partially fixed index let $A_J$ denote the partial positive sum in $A$. The conditional score is
$$
         \operatorname{Tr}((E_j-H)A_J)/\operatorname{Tr} A_J .
$$
Use the original polynomial kernel on each still-free link of the marked tick. Fix one further link at a time, choosing a child of positive trace whose conditional score does not exceed the current one. The parent is the trace-weighted mean over its children. The required traces use a ring of $s$ or $2s$ ticks, permitting one or two marked ticks. Keep the two gauge projections on a partially fixed kernel since it need no longer commute with the gauge action.

## 3. Certifying all longer clocks

For $N\ge1$ chosen terms, set
$$
 X=\frac{D_s}{N}\sum_{a=1}^N P_{i_a},
 \qquad \delta^2=\frac{B^2}{N^2}\|E_N\|_{\rm HS}^2
                    \le\frac{B(B-1)}{N}.                             \tag{2}
$$
The left side can be evaluated exactly with two-block contractions. Let $\lambda=\|T\|_{\rm op}>0$. Since $\operatorname{Tr}T^{2s}\le\lambda^s D_s$, we have $D_s/\lambda^s\le B$ and hence $\|X-A\|_{\rm HS}\le\delta\lambda^s$.

Write $t=hs+r$, $h\ge2$, $0\le r<s$. The rational output is
$$
                         Y(t)=\operatorname{Tr}(X^h T^r).
$$
The relative error is bounded by
$$
 \boxed{\displaystyle
    \left|\frac{Y(t)}{\operatorname{Tr}T^t}-1\right|
                         \le(1+\delta)^h-1 .}                         \tag{3}
$$
To prove this, expand the ordered product $(A+(X-A))^h$ and subtract its all-$A$ term. Apply trace Hölder to the $h$ separate factors with exponent $t/s$ and to the residual with exponent $t/r$, omitting it when $r=0$. These reciprocals sum to one. The Schatten $t/s$ norm of the difference is at most its Hilbert–Schmidt norm because $t/s\ge2$. This is at most $\delta(\operatorname{Tr}T^t)^{s/t}$. Each exact block has norm $(\operatorname{Tr}T^t)^{s/t}$, and the residual has norm $(\operatorname{Tr}T^t)^{r/t}$. Summing the bounds for the words with at least one error gives (3). No commutation with the residual is used.

The computation can use two rational $N\times N$ matrices. Write $n_a=\langle u_{i_a},u_{i_a}\rangle$, $G_r(a,b)=\langle u_{i_a},T^r u_{i_b}\rangle/n_a$. Then
$$
                  Y(t)=(D_s/N)^h\operatorname{tr}(G_0^{h-1}G_r).
$$
These entries use at most $s+r<2s$ ticks with two open monomial factors. Square roots of normalizing constants are unnecessary.

Set $h_*=\lfloor t_*/s\rfloor$. It suffices to stop when $4h_*^2\delta^2\le\tau^2$, guaranteed once $N\ge\max(1,4h_*^2 B(B-1)/\tau^2)$. The geometric series bounds $(1+\delta)^h-1$ by $h\delta/(1-h\delta)\le\tau$. [pace_power](external/yang_mills/ThreeReadings/WilsonPaceSampling.lean) checks the required scalar bound for $\tau=10^{-5}$ via Bernoulli.

## 4. Returning to the actual Wilson test

Together (1) and (3) give
$$
            (1-\tau)^3 c^t Z_b(t)\le Y(t)\le(1+\tau)c^t Z_b(t).
$$
Take $2s\le 2m$, $t_*=4m$, $\tau=10^{-5}$. With $u=Y(2m)/(1+\tau)$ and $v=Y(4m)/(1+\tau)$ we have $u\ge0.9999 c^{2m} Z_b(2m)$ and $v\le c^{4m} Z_b(4m)$. In particular,
$$
 \boxed{\quad Y(4m)\ge0.9496\,Y(2m)^2
             \quad\Longrightarrow\quad
           Z_b(4m)\ge0.9494\, Z_b(2m)^2 .\quad}                      \tag{4}
$$
Indeed $v\ge0.9496 u^2$ and [pace_test](external/yang_mills/ThreeReadings/WilsonPaceCylinder.lean) applies before cancelling $c^{4m}$. The bound on $u$ and the rescaling of $v$ are [pace_interval and pace_cancellation](external/yang_mills/ThreeReadings/WilsonPaceSampling.lean). One can also rule out a proposed crossing from an upper bound on this ratio, or increase the precision while keeping the original threshold.

## 5. Cost of the construction

Each short contraction is a polynomial integral on a torus of temporal length at most $2s$. Resolve vertex gauges as local variables. Every variable has bounded incidence. Expanding a single local factor of bounded arity to degree $O(M)$ uses $(M+1)^{O(1)}$ monomial choices, including the gauge coordinates, and each integration uses the preceding moment formula. Sweeping one spatial coordinate, retain the first and current planes to close periodic boundaries. There are $O(sL^2)$ active variables or local factor indices on this interface. This costs $(M+1)^{O(sL^2)}$ arithmetic operations times a polynomial in the volume. The selection takes polynomially many such contractions in $N,M,S$. The same applies to evaluation for each desired residual.

For rational input with polynomial bit length, each local list has a common denominator of polynomial bit length in $M$ and the input size. Products over all local lists also bound a common denominator for the internal sums of one contraction. The log count of summands is polynomial in the full volume and $\log(M+1)$. Normalizing by the selected traces and taking powers can increase the bit length polynomially in $N$ and $t_*$. Thus this count also permits exact rational operations with polynomial overhead in these quantities.

For an optional asymptotic consequence, let $Q$ be the **original** Wilson transfer normalized by its largest eigenvalue. Equation (1) implies
$$
                 B\le(1-\tau)^{-2}(\operatorname{Tr} Q^s)^2
$$
since $\operatorname{Tr} Q^{2s}\ge1$. This comparison does not require estimating the change in that eigenvalue under truncation. Along $b\asymp\log L$ choose $s$ odd just above $a\asymp (b/\log b)^{1/12}$ from the [short-box estimate](WILSON_SHORT_BOX_GAUSSIAN.md#1-a-bound-using-only-finite-wilson-integrals). Subject to that written estimate and coefficient enclosures of polynomial bit size, $t_*=O(L)$ and $\log(1/\tau)=O(L)$ give
$$
 \log N=O\!\left(L^3 b^{-1/4}(\log b)^{5/4}+L\right)=o(L^3),\qquad
 sL^2\log(M+1)=o(L^3).
$$
This gives a deterministic $\exp(o(L^3))$ work bound for those inputs. The finite error certificate itself is independent of the short-box estimate. Even with this asymptotic saving, a calculation at $L=25600$ can far exceed available resources. No such computation is claimed.

## 6. Checks and outstanding estimate

Run `python3 -B -W error scripts/check_wilson_row_cutoff.py | diff -u data/wilson_row_cutoff.json -`. The script checks rational Taylor orders and the interval margins. For four example positive semidefinite matrices it checks every selection inequality through 127 terms for each of three block lengths, then checks 144 trace comparisons including noncommuting residuals, zero columns and a rank-one example. The tests sum explicit column subfamilies on small matrices. They do not implement the large Wilson contractions or verify (4)'s premise for the physical family.

The open problem for this route is to bound the **relative size of the selected traces at two times**, uniformly often at the physical ceilings of [the gap criterion](WILSON_PACE.md). The error estimate alone only bounds how much an evaluation can change that ratio.
