# Five reflection classes on a tube and a third-order determinant

24 December 2026 AST · Conditional research proof · [Two clock multiples](WILSON_EXCHANGE_CLOCKS.md) · [Folded traces](WILSON_FOLDED_MOMENTA.md) · [Exact controls](scripts/wilson_parity_clocks.py) · [Lean checks](UnifiedTheory/Audit/WilsonParityClocks.lean)

## 1. The criterion

Use the same positive rectangular Wilson extraction on all fixed positive ratios, scaling conventions, compatible meshes, pressure and parameters as in [the preceding criterion](WILSON_EXCHANGE_CLOCKS.md#1-a-shorter-test-with-one-strongly-tested-symmetry-class). In particular at a physical width $r$ the lengths are measured in units of $r$, and
$$
   P=1+Y(1/8;1,1,1),\qquad Q\ge Q_*,\qquad
                       P\le c_* Q^4/(1+\log Q)^5 .
$$
All tests are at **zero spatial momentum and zero electric character**, measured above the ordinary Perron value after removing the vacuum once. $G_I$ denotes the scaled gap among simultaneous invariants of translations, center flips, the three coordinate site reflections, and exchange of the equal short axes. Use $u,v,y$ for axes of lengths $1,1,s$. Denote the scaled gap on the following union of parity classes by $G_F$:
$$
             (+++),\qquad (++-),\quad (+--),\quad (-+-),\quad (---).
                                                                     \tag{1}
$$
In words, keep the fully even class and every class odd under reflection of the long axis. No short-axis exchange condition is imposed in (1). The middle two unequal-short-axis classes in the odd list have the same energies by exchange.

Keep the lengths $S_0,\ldots,S_J=B$ in [equation (1) there](WILSON_EXCHANGE_CLOCKS.md#1-a-shorter-test-with-one-strongly-tested-symmetry-class). Use new clock and energy parameters
$$
            N=192,\qquad q=Q/(4N),\qquad
            T=\left\lfloor\frac{q B^2}{2^{24}P}\right\rfloor .
$$
**Claim.** The same conclusion of a uniform neutral gap on all sufficiently large even cubes at all sufficiently fine meshes follows under just these liminf tests.

* Require $G_F(s)\ge s^{-1/9}$ at $s=S_0,\ldots,S_J,8B$.
* Require $G_I(s)\ge Q$ at the **single** long length $2NT$, and on the invariant grid with terminal parameter $4S_0$ and a sufficiently small fixed $\beta$.

Use sufficiently large $Q_*$ and sufficiently small $c_*$ as before. No large lower bound is required in any nontrivial representation of these spatial symmetries. Three of the eight zero-momentum parity classes go completely untested on the weak grid. There is no test on any moving state. All pressure and extraction assumptions and the actual Wilson spectral estimates remain to be proved for a continuum result.

The new issues are cancellation in a reflected Fourier coefficient and several comparable positive terms in the time trace. We handle the first by choosing one of five phase multiples for each label. We handle the second by expanding a determinant as a difference of power sums. A small determinant at just one clock would not suffice.

## 2. What survives the missing parity tests

At a finite mesh conjugate by the vacuum and divide by its eigenvalue to use the reversible Markov operator with stationary law $\pi$ and one-step form $\mathcal E$. Let $\Delta$ be its one-step gap on (1) in the prescribed symmetry space. All projections used here commute with the operator. Put $H=\langle R_u,R_v\rangle$, of order four. For a function $f$ at a definite momentum and center character and of definite $R_y$ parity, write
$$
       A(f)=\left(\frac14\sum_{g\in H}|gf|^2\right)^{1/2}.
$$
It has the norm of $f$ in $L^2(\pi)$ and lies in the fully even zero-momentum neutral space. The Euclidean norm inequality gives $\mathcal E(A(f))\le\mathcal E(f)$.

**Multiplicity.** For a given momentum with zero longitudinal component, electric character and $R_y$ parity, at most four levels counting multiplicity have energy below $\Delta/81$. Suppose five orthonormal eigenfunctions $f_i$ exist. For every unit combination $f$ the gap applied to $A(f)$ gives
$$
                          \mathbb E_\pi A(f)>\sqrt{80/81}.
$$
Instead average over a Haar unit coefficient vector $a\in\mathbb C^5$. At any field the squared norm $A(f)^2$ is a quadratic form of rank at most four and trace $D=\sum_i A(f_i)^2$. At fixed trace the mean square root is maximized when four eigenvalues equal $D/4$ and the fifth is zero. Diagonalize and average over permutations of the first four, with the last null direction fixed, using concavity. The result is at most
$$
 \sqrt{D/4}\,\mathbb E\sqrt{1-|a_5|^2}=\tfrac89\sqrt{D/4}.
$$
Indeed $|a_5|^2$ has density $4(1-x)^3$ on $[0,1]$, as follows by normalizing five independent complex standard Gaussians. Integrate in $\pi$ and use $\mathbb E_\pi D=5$. This gives at most $\sqrt{80/81}$, a contradiction. At zero momentum and in one fixed triple of parities the stronger bound of one level below $\Delta/9$ holds, since the individual modulus is fully even. Use [the two-vector argument](WILSON_FOLDED_MOMENTA.md#3-low-states-cannot-cancel-at-a-fixed-momentum).

**An odd obstruction to cancellation.** Fix a transverse integer momentum $p\ne0$, with zero longitudinal momentum understood, and restrict to neutral states. For at least one of $2p,4p,8p,16p,32p$ there is **no** $R_y$-odd state of one-step energy below $\eta\Delta$, where $\eta=10^{-8}$. Otherwise take five unit eigenvectors $f_j$ of those momenta, all odd. Clip them radially at modulus two to $w_j$. Since $|f_j|\le2A(f_j)$,
$$
 \|f_j-w_j\|_2\le2\|A(f_j)-1\|_2\le2\sqrt{2\eta},
 \qquad \mathcal E(w_j)\le\eta\Delta .
$$
In particular $\mathbb E|w_j|^2\ge0.99$. For $i<j$ form the product
$$
 b_{ij}=L_{2^{j-i}}(w_i)\,\overline{w_j},\qquad
 L_k(z)=|z|e^{ik\arg z},\quad L_k(0)=0 .
$$
This is neutral at zero momentum and odd under $R_y$, so it is covered by (1). The radial map is $k$-Lipschitz by the chord inequality. Telescope differences of the two bounded factors on a stationary step. Consequently
$$
  \mathbb E|w_i|^2|w_j|^2=\|b_{ij}\|_2^2
       \le4(2^{j-i}+1)^2\eta\le4\cdot17^2\eta.
$$
But the mean square of $\sum_{j=1}^5 |w_j|^2$ is at least $(5\cdot0.99)^2$ and at most $5\cdot4+20\cdot4\cdot17^2\eta$. This is impossible. The even phase multiplier in the first factor is essential to the odd parity of the product.

These facts transfer to limiting energies at strict thresholds using $n(1-e^{-E/n})\to E$ for $n$ ticks per scaled unit. For a fixed label one may extract the successful index in the finite list of five. All arguments below have slack, so for example the odd exclusion holds below $\eta\delta/2$ when the liminf gap is at least $\delta$.

## 3. Moving labels with both signs present

For one step from $L=S_{j+1}$ to $S=S_j$, set $\delta=L^{-1/9}$ and $t=\lfloor S/(2^{16}\lceil P\rceil)\rfloor$. Use the same subtractions and notation $h,D$ as in [the earlier estimate](WILSON_EXCHANGE_CLOCKS.md#2-transport-with-a-weaker-gap-and-counting-at-a-later-clock). At the arithmetic midpoint the tested gap is at least $\delta/3$ by the ordered comparison. For this assertion take the direct sum of the five parity projections with an enlarged finite translation modulus, retaining one vacuum. Each character projection can use signed coefficients in the finite group average. The [absolute trace bounds and determinant factorization](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable) are unchanged. If a character does not contain the Perron vector the same comparison applies to its top relative to the ordinary bound, or one can include the tested fully even space as a summand.

Use the neutral trace closed by $R_y$ and by a transverse transformation $g$ followed by translation $\alpha$. Average over $\alpha$ and $g\in H$, obtaining $K_{\rm av}$. In the time reading this selects exactly zero transverse momentum and short parities $(++)$. As before the longitudinal half-period index disappears at bounded energies. Equations (2) of the earlier estimate show $|K_{\rm av}-1|\le10^{-5}$ at $S,L$ and the midpoint. Indeed the absolute tail with threshold $\eta\delta/4$ is $o(1)$ since $D(s,t/2)=o(t\delta)$ there.

In the folded reading each $g,\alpha$ still has a positive spectral sum as a function of $s$. Use the [same transverse identification at the two joins](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable), including the seam choices, and average the longitudinal center bit to obtain a nonnegative projection commuting with transfer. To recover $K_p$ for the original closing by $R_y$ and a translation, use multiplier $4\mathbf1_{g=1} e^{-2\pi i p\cdot\alpha}$ in this average. In the Cauchy–Schwarz proof of [the variation estimate (5)](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient) the multiplier costs at most four. We obtain
$$
                 |K_p(t,S)-K_p(t,L)|\le4\sqrt{4\cdot10^{-5}(4+4\cdot10^{-5})}<1/10.
                                                                    \tag{2}
$$

If $t E_p(L)\le2^{-16}$ for a nonzero neutral transverse label at zero longitudinal momentum, take a state of definite $R_y$ parity. The radial harmonics give an **even** state at each $2^j p$, $1\le j\le5$, with $t E\le1/64$. Choose one of these labels without an odd state through $\eta\delta/4$ by §2. Then $K_{2^j p}(t,L)>9/10$ for large $Q$ since $t\delta\to\infty$ and the tail is $o(1)$. At $S$, in the absence of a level with $t E\le4$ at this label, the absolute coefficient would be at most $8e^{2^{-18}-4}+o(1)<1/4$ by the multiplicity bound. This contradicts (2). The ratio of the previous to the current clock tends uniformly to zero, so the initial condition $t E\le2^{-16}$ is restored at every step.

As a result the neutral gap at $B$ on the space $p_y=0$, **nonzero transverse momentum**, is at least
$$
                            2^{42} P/B .                             \tag{3}
$$
Otherwise start as in [the counting proof](WILSON_EXCHANGE_CLOCKS.md#2-transport-with-a-weaker-gap-and-counting-at-a-later-clock) with $\lfloor B^{1/10}\rfloor$ distinct radial harmonics. At the last step $t E\le 2^{26}B^{-2/15}<2^{-16}$. Each input label is sent to $2^j p$ for some $1\le j\le5$. A fixed output therefore has at most five possible input labels, since we work with true integers. After $J$ steps at least $\lfloor B^{1/10}\rfloor/5^J$ distinct labels reach $S_0$. Their log count is at most
$$
             (4\cdot2^{18}+2)P+(P/2)\log S_0 <(\log B)/12
$$
by counting at clock $S_0$. This contradicts $J=O(1+\log P)$ and (1) of the earlier schedule. This argument uses finite lists after fixing all parameters. There is no bound on the absolute size of the first integer label.


## 4. A finite list of power sums forces a nearly straight segment

Again take $s_i=(12+i)B/16$ for $0\le i\le4$ and write $h_i=h(s_i)$. We now use the untranslated neutral trace $K(t,s)$ closed by $R_y$. At $s_i$ the moving gap in (3) and the tested parity gaps are at least $2^{40} P/B$ after transport from $B$ as in the preceding proof. For the moving statement choose a common modulus detecting every relevant nonzero transverse index at the five target points. Use the projection onto the corresponding nonzero residue classes with the longitudinal translation restriction. A large enough modulus in the longitudinal coordinate excludes nonzero longitudinal labels in the low band at $B$. This lets one apply the ordered comparison to the largest exponent of the indicated projection relative to the ordinary vacuum. Equivalently take the union of those residues with the five tested zero classes in the finite-modulus space, including the vacuum. The same absolute root bound holds by factorization at every point of the half-plane. The use of a common modulus concerns finitely many fixed boxes.

At all $2kT$ for $1\le k\le N$ the invariant gap is at least $q$ from the single test at $2NT$. Indeed the ordered ratio with left reference $T$ is at least $1/(2N-1)$ and $h(T)\le P/(4T)=o(q)$. Put
$$
                       \epsilon=e^{-q B/200}.
$$
For $k=1,\ldots,N$ the two readings give the following approximations.

* In time, retain the vacuum and at most one term of each missing parity. The latter all have **positive** sign under $R_y$. Thus there are $l_i\le4$ real numbers $u_{ij}\in[0,1]$, with $u_{i1}=1$, independent of $k$, satisfying
$$
       \left| e^{-kT h_i} K(kT,s_i)-\sum_{j=1}^{l_i}u_{ij}^k\right|\le\epsilon .
                                                                    \tag{4}
$$
Use $u_{ij}=e^{-T E_{ij}}$ for retained excitations. For the missing parities the second-level lower bound is supplied by §2. The absolute tail is at most $\exp\{8R-(T-B/4)2^{40}P/B\}$ with $R=P(1+\lceil\log_2(BQ)\rceil)$. All constants leave slack for the strict-threshold comparisons.
* In the folded reading retain the even vacuum and at most one exchange-odd term as in [the preceding proof, §3](WILSON_EXCHANGE_CLOCKS.md#3-keeping-a-single-additional-folded-level). There is a sum $v_i(k)=a_k x_k^i+b_k y_k^i$ of two geometric sequences with
$$
                         |K(kT,s_i)-v_i(k)|\le\epsilon .             \tag{5}
$$
The error uses $NT h(B/2)\le N qB/2^{25}$ and decay from $B/2$ to $s_i$ at rate at least $q/20$. In this version no comparison between the two retained coefficients is necessary.

Write $M_i(k)=e^{kT h_i}\sum_j u_{ij}^k$. The matrix $(v_{i+j}(k))_{i,j=0}^2$ has rank at most two. Define $D_*=e^{T(h_0+h_2+h_4)}$. For each permutation $\sigma$ of $0,1,2$ we have $\sum_i h_{i+\sigma(i)}\le h_0+h_2+h_4$ by convexity. One can sort the permutation, exchanging adjacent inversions using nondecrease of consecutive slopes. Divide the determinant expansion by $D_*^k$. In every product normalize each factor at its own $e^{kT h_i}$, which is at least one. Equations (4)–(5) give a difference at most $2\epsilon$ on factors of magnitude at most five. Telescoping the six products yields
$$
            \left|\det(M_{i+j}(k))_{i,j=0}^2\right| D_*^{-k}
                              \le 900\epsilon .                     \tag{6}
$$

The left side is the absolute difference of the $k$th power sums of two fixed lists $A_+,A_-$ in $[0,1]$. Their entries arise from each positive or negative permutation by choosing one $j$ per factor and multiplying the corresponding $e^{T h_i} u_{ij}$, divided by $D_*$. There are at most $3\cdot4^3=N$ terms on either side. Pad by zeros. The positive list contains 1, from the identity permutation and the vacuum in every factor.

Newton's identities express all elementary symmetric functions through order $N$ as fixed polynomials in these power sums. They are Lipschitz on the compact cube $[0,N]^N$, so evaluation of the two monic polynomials at 1 gives
$$
             0\le\prod_{b\in A_-}(1-b)\le C_N\epsilon .
$$
Hence a negative term is at least $1-(C_N\epsilon)^{1/N}$. The three possible exponential losses on that side are $T$ times
$$
 h_0+h_2-2h_1,\qquad h_2+h_4-2h_3,\qquad h_0+h_4-2h_2 .
$$
All are nonnegative, and the third is at least each of the first two by convexity. Since every $u_{ij}\le1$, at least one of the first two losses is at most $2(C_N\epsilon)^{1/N}$. This is exponentially small in $QB$, despite the possibility of four time levels with arbitrarily small separation.

On the corresponding interval $[s_0,s_2]$ or $[s_2,s_4]$ let $L(s)$ be the affine function through the two endpoint values of $h$. The concave nonnegative defect $L-h$ is at most twice its midpoint value everywhere, by taking a convex combination with an endpoint. There is therefore an absolute $c_0>0$ such that
$$
                   |h(s)-L(s)|\le e^{-c_0 QB}                        \tag{7}
$$
on one of these two intervals.

## 5. Removing the affine part

The gap propagation [over the entire long interval](WILSON_EXCHANGE_CLOCKS.md#5-a-weak-real-gap-over-the-long-interval) uses just the invariant gap at the weak samples. Thus (12) there holds and $h(B z)$ extends holomorphically with modulus at most 1 throughout $|z-1.3|<0.9$. To check the slightly larger upper radius than in that proof, for $\xi=Bz$ we have $|\xi|\le2.2B$ and $\Re\xi\ge0.4B$. The interval starting at $v=\Re\xi/2$ and ending at $v+8|\xi|/3$ lies in $[S_0,8B]$. The ratio $h(v)/g_\xi$ with $g_\xi=1/(8192|\xi|^{2/3})$ tends uniformly to zero. The angle condition therefore holds. This gives the claimed bound and continuation exactly as there.

The affine function $L(Bz)$ has modulus $O(P/B)$ on that disk from the endpoint bounds and their separation $B/8$. Slit the disk along the rescaled interval in (7), or along its middle half. At each of $3/4,1,2$ off the slit the harmonic measure of the slit is bounded below by a positive absolute constant, since there are only two fixed slit domains and finitely many points. On the slit (7) already suffices. The maximum principle for the log modulus gives
$$
         |h(B z)-L(B z)|\le e^{-c_1 QB}\qquad(z=3/4,1,2).
$$
In particular $h(2B)=5h(B)-4h(3B/4)+O(e^{-c_1 QB})$. Since $h(3B/4)\ge4h(B)/3$ and $h(2B)\ge0$, this forces
$$
                         B h(s)\le e^{-c_2 QB}\qquad(s\ge B).
$$
The [curved half-disc and pressure return](WILSON_EXCHANGE_CLOCKS.md#5-a-weak-real-gap-over-the-long-interval) now give $p_3(1,1,1/2)\le e^{-c_3 Q}$ as before, using only the invariant grid through $44 S_0$ and a sufficiently small fixed coefficient in that grid.

## 6. Recovering all eight classes on the cube

Transport (1) from $S_0$ to 1 using the same ordered comparison with reference $1/2$ as in [the preceding proof, §6](WILSON_EXCHANGE_CLOCKS.md#6-return-to-the-cube-and-scope). This gives $G_F(1)\ge Q^{-46}$. Every parity at zero momentum on the unit cube either is fully even or is odd on some axis. Coordinate permutations on the cube send that axis to $y$ and preserve the transfer and the neutral zero-momentum space. Hence the same lower bound holds for the full neutral zero-momentum gap. Apply [the dyadic comparison, §8](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) to conclude the claimed neutral gap, including the ordinary half-period trace control and [local consequence](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables).

This result still requires the specified energy tests. It supplies a reduction to smaller symmetry spaces for review. The reduction does not alone identify a nontrivial quantum field theory.


## 7. What has been checked

The [exact test](scripts/wilson_parity_clocks.py) checks the permutation losses on 3,876 convex lists, 250 choices of phase pairs and 576 determinant expansions including all 192 powers for three lists. It recomputes the degree-192 Newton coefficients by exact integer division. The [record](data/wilson_parity_clocks.json) includes the source digest.

~~~sh
python3 -B scripts/wilson_parity_clocks.py | cmp - data/wilson_parity_clocks.json
~~~

The [21 Lean deductions](UnifiedTheory/Audit/WilsonParityClocks.lean) and [axiom replay](scripts/CheckWilsonParityClocks.lean) include the numerical contradictions for multiplicity and odd overlap, the convex permutation losses and the elimination of the affine term. The use of folded transfer operators, analytic continuations, Newton's identities and the physical extraction is mathematical work for review.

