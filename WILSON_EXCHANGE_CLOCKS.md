# Two clock multiples and the odd exchange sector

24 December 2026 AST · Conditional proof for review · [Folded momenta](WILSON_FOLDED_MOMENTA.md) · [Sparse aspects](WILSON_SPARSE_ASPECTS.md) · [Scalar checks](scripts/wilson_exchange_clocks.py) · [Lean](UnifiedTheory/Audit/WilsonExchangeClocks.lean)

## 1. A shorter test with one strongly tested symmetry class

Use the real rectangular Wilson extraction, positive transfers and compatible meshes of [the invariant criterion](WILSON_INVARIANT_TUBES.md#1-statement) with compact bounds at all positive ratios. Fix a physical width $r$, scale lengths by $r$ and multiply energies by $r$. The spatial axes $u,v,y$ have scaled lengths $1,1,s$. At **zero spatial momentum and zero electric character** write $G_0(s)$ for the gap including all parities, and $G_I(s)$ for the gap in the simultaneous invariants of the three coordinate site reflections and exchange of $u,v$. Gaps are liminf distances from the ordinary Perron level after removing one vacuum. In the notation of [the pressure test](WILSON_FOLDED_MOMENTA.md#1-a-criterion-involving-only-zero-momentum-energies) assume
$$
     P=1+Y(1/8;1,1,1),\qquad Q\ge Q_*,\qquad P\le c_*Q^4/(1+\log Q)^5.
$$
Here $Y$ is the ordinary log thermal trace in Perron units. Constants $Q_*$ sufficiently large and $c_*$ sufficiently small are absolute. Put
$$
 \begin{gathered}
 n_0=8\lceil5\log_2 Q\rceil,\quad n_{j+1}=8\lceil3 n_j/16\rceil,\qquad S_j=2^{n_j},\\
 J=\min\{j:n_j\ge 2^{24} P(1+\lceil\log_2 Q\rceil)\},\quad B=S_J,\qquad
 T=\left\lfloor\frac{Q B^2}{2^{15}P}\right\rfloor .
 \end{gathered}                                                       \tag{1}
$$

**Criterion.** These tests at one width suffice for a positive physical gap in the neutral sector on all sufficiently large even spatial cubes of all sufficiently fine meshes of this extraction.

* Require $G_0(s)\ge s^{-1/9}$ at $s=S_0,\ldots,S_J,8B$.
* Require $G_I(s)\ge Q$ at $s=2T,4T$ and on the [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with terminal parameter $4 S_0$ and a sufficiently small fixed choice of $\beta$ there. Its largest length is $44 S_0$.

There are $O(1+\log P)$ weak tests, and $O(1+\log Q)$ strong tests given the pressure crossing, or $O(1+P/Q+\log Q)$ without the crossing. All strong tests now use just the fully invariant representation for the indicated symmetries. In particular there is **no strong exchange-odd test**. The logarithm of the largest aspect is $O(P(1+\log Q))$. In comparison, the earlier sparse schedule used a logarithm of order $Q^{11}$ and strong tests of all parities along the growing sequence. The constants in (1) prioritize an explicit proof over practical sizes.

The ordinary half-period trace bound and the [conditional local consequence](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) hold as well. The statement needs the Wilson inputs above and the extraction hypotheses. It does not establish them or construct continuum fields.

## 2. Transport with a weaker gap and counting at a later clock

Retain the planar subtraction
$$
 h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
 D(s,t)=t h(s)+Y(t;1,1,s)=D(t,s).
$$
We use $0\le s h(s)\le P/4$ on $s\ge1/8$, nonincrease of $s h(s)$, and $D(s,s)\le 2P+(P/2)\log s$ on $s\ge1$. These are [ordinary pressure comparisons](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle).

Take consecutive $S=S_j,\ L=S_{j+1}$. Use the new clock $t=t_j=\lfloor S/(2^{16}\lceil P\rceil)\rfloor$. Then
$$
 \frac{S}{2^{18}P}\le t\le\frac{S}{2^{16}P},\qquad
 S^{3/2}\le L\le256 S^{3/2},\qquad S\ge Q^{40}.
$$
At $s=S,L$ the neutral zero-momentum gap is at least $L^{-1/9}$. At $(S+L)/2$ the same gap is at least $L^{-1/9}/3$. Indeed use the ordered comparison with left reference $S/2$ and right endpoint $L$, losing at most $h(S/2)\le P/(2S)$ from a ratio at least $1/2$. This is valid on the zero-momentum space by choosing a sufficiently large common translation modulus at the finitely many points and using [ordinary determinant factorization](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator). As usual all lengths and moduli are fixed before refinement.

For the three points,
$$
  t h(s)\le 2^{-18},\qquad
  D(s,t/2)\le P L/(2t)+2P+(P/2)\log t=o(t L^{-1/9}).                \tag{2}
$$
For the first term in the last comparison the ratio is at most $C P^3 S^{-1/3}\le C Q^{-4/3}$. The log term divided by $t L^{-1/9}$ is $O(P^2 S^{-5/6}(1+\log S))$. Both tend uniformly to zero. Consequently in the neutral time trace closed by $R_y$ and a transverse translation, the total absolute contribution including the vacuum normalization factor $e^{t h(s)}$ of all energies at least $L^{-1/9}/30$ is at most
$$
              \exp(t h(s)/2+D(s,t/2)-t L^{-1/9}/60)=o(1).
$$

Write $K_p(t,s)$ for the transverse Fourier coefficients of that folded trace as in [§2 of the folded calculation](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient). For large $Q$ we have $|K_0-1|\le10^{-5}$ at the three points. The positive folded comparison (5) there gives $|K_p(t,S)-K_p(t,L)|<1/40$ for **every** label. At either endpoint each fixed neutral momentum has at most one level under $L^{-1/9}/30$ by [the modulus argument](WILSON_FOLDED_MOMENTA.md#3-low-states-cannot-cancel-at-a-fixed-momentum). Therefore a neutral state at $L$ of zero $y$ momentum, transverse label $p$ and $tE\le1/4$ gives a state at $S$ with the same momenta and $tE\le1$. Indeed the absolute Fourier coefficient starts above $3/4$, whereas it would finish below $1/2$ if no such state existed. The ratio $t_{j-1}/t_j$ is less than $1/4$ for large $Q$.

At $S_0$ use the **later clock $S_0$ itself** to count the surviving labels. An energy through $1/t_0$ costs at most $2^{18}P$ in the exponent at this clock. Thus the log count is bounded by
$$
       2^{18}P+Y(S_0;1,1,S_0)\le (2^{18}+2)P+(P/2)\log S_0
                                  <(\log B)/12 .                    \tag{3}
$$
This avoids a cost quadratic in $P$ from bounding the shorter-clock partition.

We claim at $B$ that the neutral gap $G_y(B)$ with $p_y=0$ and **arbitrary** transverse momentum satisfies
$$
                            G_y(B)\ge2^{26}P/B .                     \tag{4}
$$
An energy at most this threshold would have a nonzero transverse label $p$ by the first test. For $1\le j\le\lfloor B^{1/10}\rfloor$ the radial harmonics [of a single eigenfunction](WILSON_MOMENTUM_RETURN.md#4-creating-many-labeled-states-from-one) supply states at $jp$ with energies at most $2^{26} P j^2/B$. Labels are distinct by the integer lift and refinement with this finite list fixed. Multiplying these energies by $t_{J-1}\le B^{2/3}/(2^{16}P)$ costs at most $2^{10} B^{-2/15}<1/4$. Thus the entire list survives to $S_0$, contradicting (3). This also proves (4) on arbitrary further extractions.

## 3. Keeping a single additional folded level

Use the **untranslated** neutral trace $K(t,s)$ closed by $R_y$, with the subtractions above. This is evaluation at translation zero, distinct from the Fourier average $K_0$. We need it for $t=T,2T$. Put
$$
    s_i=(12+i)B/16\quad(0\le i\le4),\qquad
    \varepsilon=e^{-QB/200},\qquad
    R=P(1+\lceil\log_2(BQ)\rceil).
$$
On $3B/4\le s\le B$ the ordered comparison with left reference $B/2$ and (4) give $G_y(s)\ge2^{24}P/B$. This applies to the projection with just the longitudinal translation restriction and electric neutrality. The [time reading](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) now gives
$$
  \left|K(t,s_i)e^{-t h(s_i)}-1\right|
       \le\exp\{8R-(t-B/4)2^{24}P/B\}\le\varepsilon .              \tag{5}
$$
Here $R=o(QB)$ and $T\ge QB^2/(2^{16}P)$. The closure removes all longitudinal momenta except zero and a possible half-period index, excluded at bounded energy by the integer lift. No positivity of the nonvacuum signs in this reading is required.

In the [folded reading](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) the spatial length is $2t$. Each of the four transverse bit choices has the **same endpoint** at both ends and a positive transfer, after removing the seam stacks and averaging the longitudinal bit. These endpoints are neutral, invariant under translations and even under all site reflections. Let $S_{uv}$ exchange the two short axes. Split the endpoints by $(1\pm S_{uv})/2$. Denote the resulting nonnegative sums by $K_+(t,s)$ and $K_-(t,s)$. Then
$$
                       0\le K_-(t,s)\le K_+(t,s).                  \tag{6}
$$
In fact for each endpoint measure $C$ the difference is the mixed matrix element between $C$ and $S_{uv} C$. Both are nonnegative measures. The center projection on the doubled axis averages two substitutions on fields and preserves positivity, as does transfer with the real Wilson weight. This argument may regularize both ends by one transfer first. Thus it is the positivity of the kernel on fields, in addition to its nonnegative spectrum, that gives (6). Exchange need not preserve an individual seam choice.

The even part has the vacuum and a gap of at least $Q$ by the tests at $2T,4T$. In the odd part at most one state counting multiplicity can have energy $<Q/9$. The modulus of any linear combination of two such states lies in the tested even space, including the vacuum. The Haar average over unit coefficients in $\mathbb C^2$ used in [the modulus argument](WILSON_FOLDED_MOMENTA.md#3-low-states-cannot-cancel-at-a-fixed-momentum) gives the same contradiction here. This decision can be made on the regulator with a slightly smaller strict threshold, or after extraction with strict inequalities. All seam choices use the same operator after seam removal.

Consequently for each of the two clocks the even and odd parts separately have the form
$$
     K_+(t,s_i)=a_* x^i+e_i^+,\qquad
     K_-(t,s_i)=b_* y^i+e_i^-,\qquad
     x=e^{B h(2t)/32}\ge1,\quad 0\le y\le x .                       \tag{7}
$$
Here $a_*,b_*\ge0$, and $y=x\exp(-B E_{\rm odd}/32)$ when the extra state is present. Put $b_*=y=0$ when it is absent, with the convention $0^0=1$. The errors are nonnegative and
$$
      e_i^++e_i^-\le
        \exp\{t h(B/2)+8R-(s_i-B/2)Q/20\}\le\varepsilon .            \tag{8}
$$
Indeed use the earlier time reading at $B/2$ for the absolute sum, and use $h(2t)\le Q/90$ for the folded exponent $(h(2t)-E)/2$. The bound $2T h(B/2)\le QB/2^{15}$ leaves strict slack. For a regulator proof one retains the largest odd level if present and uses the liminf for the second, with slack in (8). The coefficients included at $s_0=3B/4$ are bounded by the same earlier total sum times a fixed factor. Subsequence extraction then gives (7)–(8), including the possibility that a retained level escapes.


## 4. The three by three determinant

Let $p_i=\exp(T[h(s_i)-h(s_0)])$. We have $p_0=1$ and $0<p_i\le1$. Normalize (7) at the two clocks by $e^{t h(s_0)}$, separately. Equations (5)–(8) give
$$
 \begin{split}
    |p_i-r_i|&\le2\varepsilon,\qquad r_i=a x^i+b y^i,\\
    |p_i^2-q_i|&\le2\varepsilon,\qquad q_i=c z^i+d w^i,
 \end{split}                                                       \tag{9}
$$
with nonnegative weights and nodes. In particular $a\ge1/3$ because of (6) at $i=0$. Also $b\le2$ and $y\le x\le2$ from $a x^4\le r_4\le1+2\varepsilon$.

For any list $v_0,\ldots,v_4$ put $\mathcal H(v)=(v_{i+j})_{0\le i,j\le2}$. Since $q$ is the sum of two geometric sequences, $\det\mathcal H(q)=0$. But $r_i^2$ is the sum for three nodes $x^2,xy,y^2$ with weights $a^2,2ab,b^2$. The squared Vandermonde determinant gives
$$
 \det\mathcal H(r^2)
      =2a^3 b^3 x^2 y^2(x+y)^2(x-y)^6\le 3000\varepsilon.           \tag{10}
$$
The factor $(x+y)^2$ comes from $x^2-y^2$. For the inequality, the entries of the two matrices have magnitude at most 4 and differ by at most $8\varepsilon$. Telescope the three factors in each of six products. This estimate holds with coincident nodes as well.

If $y\ge1$ the list $r$ is nondecreasing. If $y<1$, use $x\ge1$, $a\ge1/3$ and $b\le2$ to bound
$$
  [b y(1-y)]^6\le108\det\mathcal H(r^2),\qquad
  r_1-r_4\le b y(1-y^3)\le3b y(1-y).
$$
Thus in both cases $p_1-p_4\le C\varepsilon^{1/6}$. Comparing from index 1 discards any exceptional contribution at index 0 when $y$ is tiny. Since $p_1\ge1/4$, also $p_4\ge1/8$ for large $Q$. By monotonicity of $s h(s)$,
$$
     \frac3{13} T h(B)\le T[h(s_1)-h(B)]
              =\log(p_1/p_4)\le C'\varepsilon^{1/6}.
$$
We conclude
$$
                         B h(s)\le e^{-QB/2400}\qquad(s\ge B).       \tag{11}
$$
In particular there is no initial clock calibrated to a tiny unspecified moving gap. The stronger size $P/B$ in (4) lets both times fit into one estimate.

## 5. A weak real gap over the long interval

Return to the projection with the symmetries of $G_I$ and one common large translation modulus. For $S\le s\le L$ between consecutive weak tests, including $B,8B$, we have $L\le256S^{3/2}$. The ordered comparison with left reference $S/2$ gives
$$
 G(s)\ge\frac1{512\sqrt S}L^{-1/9}-\frac P{2S}
                      \ge\frac{1}{2048 s^{2/3}}.                    \tag{12}
$$
Indeed $256^{1/9}<2$ and $P S^{-1/3}=o(1)$. For the analyticity argument of [the sparse proof](WILSON_SPARSE_ASPECTS.md#3-the-analytic-extension-with-a-variable-real-gap) take $R_z=|z|\le2B,\ \Re z\ge 2S_0$, $v=\Re z/2$ and $g_z=1/(8192 R_z^{2/3})$. Then $[v,v+8R_z/3]\subset[S_0,8B]$ and its upper end is at most $4R_z$, so the gap is at least $g_z$ throughout. For $b_z=h(v)/g_z$ we have
$$
 b_z\le C P R_z^{2/3}/\Re z .
$$
The [isolation sector](WILSON_VACUUM_TAIL.md#2-a-sector-that-widens-as-the-exponent-decreases) with range parameter $g_z R_z/3$ thus covers such $z$ whenever
$$
           b_z\le e^{-100},\qquad \Re z\ge C_0 P^{1/3} R_z^{8/9}    \tag{13}
$$
for large enough $C_0$. Indeed $|z-v|\le R_z$ and the latter bound ensures $\Re z/2>100\sqrt{b_z}\, R_z$ by cubing. Zero values on the real interval already give the desired vanishing by monotonicity and analyticity. Otherwise the holomorphic continuations agree on overlaps by vertical projection and the bound on $|h(z)|$ is at most $2g_z\sqrt{b_z}\le1$.

For $\Re w>0,\ |w|<1.8B$ now take
$$
                    z=2S_0+w+S_0^{1/9}w^{8/9}                      \tag{14}
$$
with principal power. We have $|z|\le4\max(S_0,|w|)$ and $|z|<2B$ for large $Q$, since $S_0/B\to0$. The inequality $\cos(4\pi/9)>1/8$ gives
$\Re z\ge S_0^{1/9} R_z^{8/9}/32$. Hence (13) holds since $S_0^{1/9}/P^{1/3}\to\infty$ and $b_z\le C P S_0^{-1/3}\to0$. Apply the [fixed slit estimate](WILSON_SPARSE_ASPECTS.md#4-a-curved-image-of-a-half-disc) on $1.2B\le w\le1.4B$ with (11). The harmonic measure at $w=S_0$ is at least $c S_0/B$, giving
$$
                    h(s)\le e^{-c_1 Q S_0}\qquad (s\ge4S_0).        \tag{15}
$$
This explains why the weak tests can replace the large-gap samples even in the analytic step.

## 6. Return to the cube and scope

Apply [the final return](WILSON_SPARSE_ASPECTS.md#5-end-of-the-return) with terminal parameter $4S_0$ and $g=\beta Q$ for $\beta>0$ sufficiently small compared with $c_1$. In particular the ordinary pressure, with three finite periods and bulk removed, satisfies
$$
                 p_3(1,1,1/2)\le e^{-c_2 Q}.
$$
For the neutral zero-momentum space with all parities the comparison from $S_0$ to 1 now gives
$$
             G_0(1)\ge S_0^{-1/9}/(2 S_0-1)-h(1/2)
                                  \ge Q^{-46}.
$$
This uses $S_0\le256 Q^{40}$ and the exponential pressure just obtained. The [dyadic momentum proof with the product estimate](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) applies with $H=c_2 Q,\ W=2+P+Q$, proving the claim.

Every comparison here uses only limits at fixed geometry before making a choice of sufficiently large parameters. The exponent $-1/9$ concerns scaled energies. In the example $Q=K\sqrt r(1+\log r)^{5/4}$ with $P\le1+C r^2$, the required physical energy on the weak grid is only $1/(r s^{1/9})$. Proving the simultaneous tests on an actual continuum trajectory remains open.


## 7. Checks

The [arithmetic controls](scripts/wilson_exchange_clocks.py) compute the determinant by all six permutations at 5,148 rational configurations, including 3,960 with nonzero squared-list determinant. They test 6,174 examples of the endpoint inequality with a positive symmetric two by two transfer and twelve schedules using binary logarithms. The [record](data/wilson_exchange_clocks.json) does not certify a lower bound on a Wilson gap.

~~~sh
python3 -B scripts/wilson_exchange_clocks.py | cmp - data/wilson_exchange_clocks.json
~~~

The [Lean lemmas](UnifiedTheory/Audit/WilsonExchangeClocks.lean) and [axiom list](scripts/CheckWilsonExchangeClocks.lean) include the rank and determinant identities, the bound by the sixth power, and selected error and pressure estimates. The lattice and analytic arguments are separate.

