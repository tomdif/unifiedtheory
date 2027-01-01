# Two time lengths and a weak test on one line of moving states

24 December 2026 AST · Conditional proof for review · [Klein bottle argument](WILSON_KLEIN_TUBES.md) · [Invariant comparisons](WILSON_INVARIANT_TUBES.md) · [Checks](scripts/wilson_two_length_fold.py) · [Record](data/wilson_two_length_fold.json) · [Lean arithmetic](UnifiedTheory/Audit/WilsonTwoLengthFold.lean)

## 1. Sufficient conditions

Assume the rectangular extraction, compatible meshes and spectral comparisons of [the invariant test](WILSON_INVARIANT_TUBES.md#1-statement), at a fixed physical width $r$. Measure lengths in units of $r$, energies in units of $1/r$. The spatial sides are $(1,1,s)$ on axes $u,v,y$. As there, let
$$
 P=1+Y(r/8;r,r,r),\quad Q\ge Q_*,\quad P\le c_* Q^4/(1+\log Q)^5 .
$$
Here $Y$ is the log ordinary thermal trace in Perron units at physical lengths. Take a parameter
$$
                       e^{-\sigma Q}\le\delta\le1
$$
with $\sigma>0$ a sufficiently small absolute constant. Choose $B$ the first power of two at least 16 satisfying, with $R=P(1+\lceil\log_2(BQ)\rceil)$,
$$
 QB\ge10^{60} R,\qquad Q\delta B^2\ge10^{60}P R .
$$
Set
$$
             a=\lceil B+10^8 R/\delta\rceil,\qquad
             A=\lceil 32 QB/\delta\rceil .                          \tag{1}
$$
The large constants simplify the estimates. In particular these calendars are not designed for numerical simulations.

Use only **electric-neutral** gap tests, relative to the ordinary Perron state. All are liminf conditions on the compatible refining meshes, with the vacuum removed once.

1. At $s=B$, require a gap of **$200\delta$** on the single line $p_y=p_v=0$, arbitrary $p_u$. Include the zero momentum states. As in the [line calculation](WILSON_KLEIN_TUBES.md#6-optional-smaller-test-at-nonzero-momentum), one can instead require the entire zero momentum sector and the point-group invariants on the union of the two short-axis lines at nonzero momentum, at a fixed extra factor in the threshold.
2. At $s=2a,2A$ require a gap of **$Q$** at zero momentum even under the three coordinate site reflections. Include both exchange parities of the equal axes.
3. Use $G^{\rm inv}\ge Q$ on [the rational grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) through $11B$ with the addition in §4 below. These are all zero-momentum, reflection-even and exchange-even tests.

Then the neutral gap is uniformly positive in physical units on every sufficiently large even spatial cube of all sufficiently fine meshes of the extraction. The ordinary half-period trace bound and the local cylinder conclusion follow as in [the earlier neutral comparison](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). The strong bound is now used **only at zero momentum**. The cost is two long zero-momentum tests. The spectral inputs, the continuum extraction and the construction of physical fields remain open.

For example $\delta=Q^{-8}$ gives $B\delta\to0$ under the pressure hypothesis. Indeed
$$
 B\le C(1+P/\sqrt{Q\delta})[1+\log(PQ/\delta)] ,                    \tag{2}
$$
by substitution and dyadic rounding. The moving gap in test 1 may thus be much smaller than $1/B$ in scaled units. For that choice of $\delta$ both long aspects remain polynomial in $Q$.

## 2. Two readings with different restrictions

Use the ordinary bulk and planar subtractions
$$
 D(s,t)=F(1,1,s,t)-st\,p_2(1,1),\qquad
 h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
 D(s,t)=t h(s)+Y(t;1,1,s),
$$
where the last $Y$ is now expressed in scaled units. Use [the square comparison](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle), giving
$$
    0\le s h(s)\le P/4\quad(s\ge1/8),\qquad
    s h(s)\ \text{nonincreasing},\qquad
    D(s,s)\le 2P+(P/2)\log s\quad(s\ge1).
$$
By pressure monotonicity in each argument $D(s,B/4)\le 8R$ for $B/4\le s\le B$. In particular
$$
                 D(s,t)\le t h(s)+8R\quad(t\ge B/4).                \tag{3}
$$

Let $K(t,s)$ denote the neutral partition at clock $t$ closed by the reflection $R_y$, with these same subtractions. Work on common subsequences through any finitely many rational shapes used below. All the following inequalities are limiting inequalities. Possible further extraction does not change the estimates.

* In the time reading only $p_y=0,\pi$ survive, with signs. The bounded-energy $\pi$ possibility disappears in the mesh limit by [the integer lift](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube) and the compact bounds. Write $G_y$ for the neutral gap at $p_y=0$, with arbitrary short-axis momenta. If $G_y(s)\ge d$, for $B/4\le s\le B$ and $t>B/4$,
$$
       \big|K(t,s)e^{-t h(s)}-1\big|\le
                        \exp\{8R-(t-B/4)d\}.                        \tag{4}
$$
Indeed the vacuum sign is positive. Bound the rest absolutely by the ordinary earlier thermal trace.
* In the folded reading, at $t=a,A$ the projection of test 2 contains every endpoint vector. Thus for $s>s_0\ge B/4$ with $s\le B$,
$$
 K(t,s)=C_t e^{s h(2t)/2}+E(t,s),\qquad C_t\ge0,\qquad
 0\le E(t,s)\le\exp\{t h(s_0)+8R-(s-s_0)Q/4\}.                     \tag{5}
$$
Use [the two equal end walls](WILSON_KLEIN_TUBES.md#31-the-two-readings). The coefficients in this positive spectral sum are independent of $s$. One positive transfer on each end regularizes the endpoint measures. Use $h(2t)\le Q/2$ and bound the sum at $s_0$ by (3) in the time reading. This also bounds $C_t$ on the fixed geometries and allows passage to a common subsequence. A lower estimate of $C_t$ is unnecessary.

Here is the extra zero-momentum assertion for (5). Use $x$ for the new doubled spatial axis, and $J(x,u,v)=(x+t,u,v)$. With the two transverse electric bits fixed, the seam removal on the second strip gives the endpoint constraint $V(Je)=\eta(e)V(e)$ with one independent Haar variable per pair. The sign $\eta$ is a fixed transverse seam cochain pulled back from $u,v$, trivial on $x$ links. Averaging the $y$ bit projects both ends onto even $x$ center character. The transverse flips already preserve each endpoint law since they act on paired links together. Any translation or coordinate site reflection commutes with $J$ and preserves $\eta$ up to a coboundary of a vertex sign $w(u,v)$. In the transverse directions this just moves a chosen seam to a parallel representative. The coboundary change has no effect on the physical endpoint functional. Use the vertex sign gauge $g$ equal to one on the first strip and $w$ on the second, so $g(Jp)g(p)=w(p)$. This also respects pairing of the two joining $x$ links. The change of variables preserves the individual Haar choices. The even $x$ projection commutes with these actions on physical functions. This proves invariance under all translations and all three site reflections. Exchange may permute the transverse bits, which is why test 2 includes both signs.

We will compare at $s=(1-w)B$ and $B$, for $0<w<1/2$. Suppose both relative errors (4) and the error (5) at $s$ are at most $\epsilon\le1/2$. Nonnegativity of $h(2t)$ and of the remainder gives $K(t,s)\le K(t,B)+\epsilon$. Since $e^{t h(B)}\ge1$,
$$
 (1-\epsilon)e^{t h(s)}\le(1+2\epsilon)e^{t h(B)},\qquad
              t w h(B)\le t[h(s)-h(B)]\le6\epsilon .               \tag{6}
$$
The second line uses monotonicity of $s h(s)$. The comparison uses relative errors in the original time reading even when the leading exponent there is large.

## 3. First time length

By [compression to one line](WILSON_KLEIN_TUBES.md#2-from-one-momentum-line-to-the-plane-at-the-pivot), test 1 gives $G_y(B)\ge\delta$ with slack. The [determinant comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) on this projection, using the finite translation subgroup as in the [two-readings proof](WILSON_KLEIN_TUBES.md#31-the-two-readings), gives for rational $0<w<1/2$
$$
          G_y((1-w)B)\ge(1-2w)\delta-2w h(B/2).                    \tag{7}
$$
Choose a rational $w$ between $w_0=\min(1/16,\delta B/(64P))$ and $2w_0$. Since $h(B/2)\le P/(2B)$ the right side of (7) is at least $\delta/2$. Also $w\ge1/(64P QB)$ by the second condition defining $B$.

Use $t=a$. The exponent on the right of (4) is at most $-10^6 R$ for both lengths. With $s_0=B/4$ in (5),
$$
    a h(B/4)+8R\le 2P+10^8 P R/(\delta B)+8R
                                    \le QB/1000 .
$$
Since $s\ge7B/8$, (5) gives error at most $e^{-QB/32}$. Thus (6) and $P\le Q^4$ imply
$$
                            h(B)\le e^{-10^5 R}.                   \tag{8}
$$
In particular the price of a small $w$ is absorbed by $R$.

## 4. An intermediate continuation

Add the invariant tests at $B/8,B/4,B/2,B,2B,4B,8B$ to either grid. These seven and the ordered comparison give a gap at least $q=Q/8$ for the enlarged invariant projection on $[B/8,5B]$. Indeed between successive points use left endpoint $B/16$ in the comparison and the upper one of the two points as test. The ratio is at least $1/3$ and $h(B/16)\le4P/B$. Take one common translation denominator large enough for all the finitely many invariant tests. The projected list contains the Perron branch and its reciprocal roots satisfy the ordinary modulus bound by [determinant factorization](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator).

We only need
$$
                              h(B/2)\le 10^{-8}\delta.             \tag{9}
$$
To see it, apply [the isolation sector](WILSON_VACUUM_TAIL.md#2-a-sector-that-widens-as-the-exponent-decreases) with origin $B/8$, energy unit $q$, scaled coordinate $q(s-B/8)$ and $T=qB/2$. Its input $b=h(B/8)/q\le16P/(QB)$ is less than $e^{-100}$. If zero, monotonicity suffices. Otherwise the disk $|s-B|<3B/4$ lies inside the sector. In fact $|s-B/8|\le13B/8$, $\Re s-B/8>B/8$, and $13\cdot100\sqrt b<1$. The real interval used in the sector argument ends at $B/8+8T/q<5B$. Consequently $h(s)/q$ extends holomorphically to this disk with modulus at most one.

Use $z=(s-B)/(3B/4)$ and remove the slit $[0,1/3]$ from the unit disk. Its harmonic measure at $z=-2/3$ is at least $1/54$. Indeed the positive potential
$$
               v(z)=\int_0^{1/3}\log\left|\frac{1-tz}{z-t}\right|\,dt
$$
is zero on the circle, continuous and bounded above by three on the slit, and harmonic off it. For the upper bound integrate the positive part of $-\log|z-t|$ and use $|1-tz|\le4/3$. At $-2/3$ the ratio under the logarithm is at least $11/9$, and $\log(11/9)\ge 1-9/11>1/6$. Compare the harmonic measure with $v/3$. On the slit the bound (8) holds by monotonicity. Applying the maximum principle to $\log|h/q|$ gives
$$
                   h(B/2)\le q\exp(-10^5 R/54)\le e^{-1000R}.
$$
Since $1/\delta\le QB^2$, this proves (9). The continuation uses no moving gap at $B/2$.

## 5. Second time length and the return to a cube

Now use $t=A$ at $s=3B/4,B$. By (7) and (9) both time gaps are at least $\delta/3$. The right side of (4) is below $e^{-QB}$. With $s_0=B/2$,
$$
            A h(B/2)+8R\le 33 QB/10^8+8R\le QB/1000 .
$$
So (5) has error at most $e^{-QB/32}$. Apply (6) with $w=1/4$,
$$
                   B h(s)\le e^{-QB/64}\qquad(s\ge B).             \tag{10}
$$
This is why a preliminary bound like (9) suffices. It pays for the longer clock while leaving the suppression exponent proportional to $QB$.

Apply [the invariant grid and transport argument](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with the present $B$, $g=\beta Q$ for a small fixed $\beta\le1/64$, $M_0=1+16P/g^2$ and the threshold $\epsilon$ of [the root potential estimate](WILSON_ROOT_POTENTIAL.md). For specificity use the grid of that argument through $11B$, with $s_0=1/4$ if $h(1/4)\le\epsilon g$, and the first crossing of $\epsilon g$ otherwise, guaranteed before $B$ by (10). It has $O(1+\log Q+\log B)$ points. The construction without locating a crossing uses $O(1+P/Q+\log B)$. The seven added tests act first and do not require knowing the crossing. The real interval $[s_0,11B]$ then has projected gap at least $g$. The root estimate uses $T=gB$ and left length $g/8$ with no polynomial restriction on $T$. If $h(1/4)>\epsilon g$, it would give
$$
       g/8\le C\sqrt{M_0}(1+\log M_0)^{5/2},
$$
inconsistent with the pressure hypothesis for sufficiently small $c_*$ and large $Q_*$. The vacuum tail and [ordinary pressure comparisons](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect) now give
$$
               h(1/2)+p_3(1,1,1)\le e^{-c Q}.                       \tag{11}
$$

For the last step keep the dependence on $\delta$. From (2), $\log B\le C+C\log Q+\tfrac12\log(1/\delta)$ for $\delta\ge e^{-\sigma Q}$, $0<\sigma\le1$. Choose $\sigma$ sufficiently small relative to the absolute $c$ in (11), then take $Q_*$ sufficiently large. Comparison from $B$ down to 1 with left endpoint $1/2$ as in (7) gives
$$
       G_y(1)\ge\delta/(2B-1)-h(1/2)\ge\delta/(4B).
$$
All three axes are equivalent on this cube. Apply [the product compression](WILSON_KLEIN_TUBES.md#4-transport-to-the-unit-cube) to get $G^0(1)\ge\delta/(400B)$ on the whole neutral subspace. With $t=\lceil 10^6 B(P+Q)/\delta\rceil$ the earlier thermal trace at $1/8$ bounds the neutral excited trace at $t$ by $e^{-Q}$. By [neutral enlargement](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables),
$$
      \log(1+U^0(t;2t,2t,2t))\le e^{-Q}+8t^4p_3(1,1,1)\le e^{-c'Q}.
$$
This last inequality needs $\sigma$ small because $t$ may now be exponential in $Q$. The indicated estimates give $4\log t\le 6\sigma Q+O(1+\log Q)$. Restore physical lengths and pass this one-geometry test with slack to all sufficiently fine compatible meshes. The [neutral amplification](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) gives the stated conclusion on large cubes. No claim about a uniform gap in all electric sectors is needed.

## 6. Finite checks

The [rational calculation](scripts/wilson_two_length_fold.py) tests 45 sets of proposed lengths and both clock budgets, including very small $\delta$. The sample choices check the finite comparisons only, independently of the eventual $\sigma,Q_*$ conditions. It also checks the sign gauges on 188416 combinations of seam, site and shift data. The [Lean deductions](scripts/CheckWilsonTwoLengthFold.lean) cover scalar bounds in (4)–(11), including the slit and time comparisons. All spectral, geometric and analytic steps are separate.

~~~sh
python3 -B scripts/wilson_two_length_fold.py --write
~~~
