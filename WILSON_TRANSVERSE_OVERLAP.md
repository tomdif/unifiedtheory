# Recovering ordinary cut independence from either symmetric trace

28 December 2026 (New York) · Analytic proof for review · [Forward implication](WILSON_QUOTIENT_OVERLAP.md) · [Spatial propagation](WILSON_TWIST_CUBE_PROPAGATION.md) · [Scalar checks](UnifiedTheory/Audit/WilsonTransverseOverlapBounds.lean)

## 1. A reverse estimate at the same coefficient

Take the ordinary periodic isotropic Wilson box of even clock $s$ and spatial side $M\ge s$. Use the [opposite-cut variation](WILSON_QUOTIENT_OVERLAP.md#1-the-criterion) $\delta(s;M)$, forgetting spatial center flips independently at the two cuts. Let $D$ be either the ordinary partition $Z$ or the symmetric magnetic sum $Z^*=\frac18\sum_F Z_F$, where $F$ runs through all 64 twist graphs. Both have positive power sums with unit multiplicity in every direction and the ordinary Perron value by [the twist identities](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes).

Write $z^D$ for the corresponding trace in ordinary Perron units, and $\epsilon=z^D(s;M,M,M)-1$. Then
$$
              \boxed{\delta(s;M)\le\sqrt{\epsilon}+38\epsilon.}    \tag{1}
$$
For $D=Z$ the same bound holds with 2 in place of 38, even on the unquotiented cuts. The coefficient 38 allows for the other case in which the ordinary transfer can have several nearly degenerate leading sectors. All the variation bounds concern the ordinary thermal measure.

## 2. Reading the same rectangle in three more directions

Use $D=Z^*$ here. In the transverse clock $i\in\{1,2,3\}$ denote the top value for spectators $(s,M,M)$ by $\Lambda_i$. Let $\Lambda$ be the top value for the original spatial cube. We have
$$
                          \Lambda_i^M\ge\Lambda^s .                 \tag{2}
$$
Indeed for any integer $w$ compare $D(s,w,M,M)$ with $D(M,w,M,M)$ by raising the power sum in the first variable from $s$ to $M$. The former is at least the latter to power $s/M$. Taking $w$th roots and then $w\to\infty$ proves (2). In particular the original partition $D(s,M,M,M)$ divided by $\Lambda_i^M$ is at most $1+\epsilon$.

In that transverse clock let $N_i$ be the ordinary zero-electric-character partition. Then $Z\ge N_i\ge\Lambda_i^M$. Under the twist representation, $D-N_i$ is exactly one eighth of the sum of twist integrals having at least one edge **not incident** on $i$. Therefore
$$
           \sum_{F\text{ with a nonincident edge at }i} Z_F
                            \le8\epsilon Z .
$$
Every nonempty star with edges $0k$ is included in at least two of these three bounds. In fact a single edge is counted twice and a star with two or three edges is counted three times. All twist integrals are nonnegative. Thus for $N$ the neutral partition in the original clock,
$$
          B:=8N/Z-1=\sum_{a\ne0} Z_a/Z\le12\epsilon .              \tag{3}
$$
The estimate does not require twisting the measure used to observe the two cuts. It uses all three other clock readings of the auxiliary magnetic partition.

## 3. From twist weights to the actual joint law

Use the notation $q,h,w$ of [the overlap calculation](WILSON_QUOTIENT_OVERLAP.md#2-how-overlap-controls-the-total-neutral-weight) at period $s$. In particular $w=N/Z$. The projected neutral law has density $q_0=h^2/w$. Nonnegativity of each of the eight half-period kernels gives
$$
       q\le 8h^2=(1+B)q_0,\qquad
                    \|q-q_0\|_{\rm TV}\le B .                     \tag{4}
$$
This is a one-sided density bound. The second inequality follows by integrating the positive part of the difference. Marginal variation costs at most the same $B$.

Let $\phi$ be the unit positive Perron vector, $\pi=\phi^2$ in cut Haar density. The neutral Perron-normalized trace $z_0(s)$ lies between one and $1+\epsilon$. The square root of $q_0$ is the normalized neutral half-period kernel. Its inner product with $\phi\otimes\phi$ is $1/\sqrt{z_0(s)}$. By factoring a difference of squares and applying Cauchy,
$$
       \|q_0-\pi\otimes\pi\|_{\rm TV}
                      \le\sqrt{1-1/z_0(s)}\le\sqrt\epsilon .
$$
The marginal differs from $\pi$ by at most $1-1/z_0(s)\le\epsilon$ in variation, since its spectral mixture gives that mass complement to the vacuum. The triangle inequality and the two marginal replacements now give $\delta\le\sqrt\epsilon+2\epsilon+3B$. Apply (3). When $D=Z$, use the full half-period kernel in the same inner product and marginal arguments directly, followed by the optional contraction to the quotient.

## 4. A return at the original aspect ratio

Assume the [single-cube comparison](WILSON_TWIST_CUBE_PROPAGATION.md) at $L=96j$ with $j$ sufficiently large. Its hypothesis can be supplied by either $R(j;L,L,L)\le1/12$ or, for even $j$, $\delta(j;L)\le1/32$. The same argument works with the explicit onset there at $L=290j$.

For all even $s\ge L$ and $M\ge2s$ the successful symmetric trace satisfies
$$
           \log z^D(s;M,M,M)\le (M/s)^3 e^{-0.86s/L}
$$
by [spatial enlargement](WILSON_TWIST_CUBE_PROPAGATION.md#3-recovering-the-entire-family). Consequently at the original aspect of the shorter test we obtain
$$
        \boxed{\qquad \delta(s;96s)<1/32\qquad(s\ge26L,\ s\text{ even}).\qquad} \tag{5}
$$
Indeed $y=96^3 e^{-0.86\cdot26}$ has $y/(1-y)<1/5000$. This follows using the first 61 Taylor terms as a lower bound for $e^{0.86\cdot26}$. Thus $\epsilon\le e^y-1\le y/(1-y)<1/5000$, and $1/70+38/5000<1/32$. At fixed aspect (1) gives exponential decay in $s/L$.

Under the stated analytic comparisons, **existence** of a bounded physical sequence of sufficiently large single-cube tests at $L=96j$ is therefore equivalent for the two criteria. One direction is (5), which can use $s=26L$. In the other direction use the [rectangle bound (2)](WILSON_TWIST_CUBE_PROPAGATION.md#1-the-input-and-the-output) with time $4s$ and spatial side $96(4s)$. For instance $s=40L$ gives $384^3\le e^{0.86\cdot40}/40$. In both directions the new spatial side in physical units is at most a fixed multiple of the old one, and the coefficient is unchanged. This is an implication at enlarged sizes. It does not show both thresholds on the identical finite box.

In the previously established [strong-coupling range](WILSON_SECTOR_PAIR_UPPER.md#4-an-explicit-range-on-wilson-lattices), using those inputs with $0\le\beta\le0.842$ gives $\log z(s;96s,96s,96s)\le96^3 e^{-0.05s}$ at even $s\ge1800$. This is already smaller than the bound in the calculation of (5), so the ordinary cut criterion holds there. The comparison has no extension here to the required $\beta\to\infty$.

The [replay](scripts/wilson_quotient_overlap_checks.py) checks the rational return constants and the star counts, and tests the density domination on finite models. The analytic propagation is a dependency. The argument leaves open a first bounded physical scale at which either Wilson input holds, as well as the continuum existence and reconstruction steps.

