# A long-tube test with no reflection-odd gap input

24 December 2026 AST · Conditional proof for review · [Signed traces](WILSON_SIGNED_CLOCKS.md) · [Invariant grid](WILSON_INVARIANT_TUBES.md) · [Triple reflection test](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md)

## 1. Statement

Use [the common positive rectangular extraction and compatible meshes](WILSON_INVARIANT_TUBES.md#1-statement). The spatial periods in units of a physical width $r$ are $(1,1,s)$ on axes $u,v,y$. Energies are multiplied by $r$. Keep
$$
 \begin{split}
 P&=1+Y(r/8;r,r,r),\qquad
 B=\left\lceil C_B(1+P/Q)[1+\log(1+P/Q)]\right\rceil,\\
 Q&\ge Q_*,\qquad P\le c_*Q^4/(1+\log Q)^5 .
 \end{split}
$$
Here $Y$ is the ordinary log thermal trace in Perron units at physical lengths. Use the same two choices of rational grid $\mathcal S$ as in [the invariant argument](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples). All gap inputs are liminf conditions along the compatible meshes, relative to the ordinary Perron value. Use sufficiently large absolute $C_B,Q_*$ and sufficiently small absolute $c_*$.

At the long period $s=B$ write $R_i$ for the coordinate site reflections, $S$ for exchange of $u,v$, and $G=\langle R_u,R_v,R_y,S\rangle$ of order 16. Write $p$ for the integer spatial momentum labels, each modulo the number of ticks in the corresponding period. Define two sets
$$
             \mathcal C=\{p_y=0\},\qquad
             \mathcal D=\{p_u=p_v\text{ or }p_u=-p_v\}.
$$
The two signs in $\mathcal D$ give the same test up to reflection. A momentum set means the direct sum of its character spaces **before** taking invariants. The following three gap bounds suffice.

1. At $B$ require gap $Q$ in the electric-neutral, zero-momentum space even under the three coordinate reflections. Remove the vacuum once. Both exchange parities are included.
2. At $B$ require energies at least $Q$ in the electric-neutral $G$-invariants supported on the **nonzero, even** momenta in $\mathcal C\cup\mathcal D$. Here even means every integer component is even. There is no test of any reflection-odd state at zero or nonzero momentum.
3. At each $s\in\mathcal S$ use $G^{\rm inv}(s)\ge Q$, the zero-momentum electric-neutral gap invariant under the three coordinate site reflections and the short-axis exchange. With a pressure crossing available the grid has $O(1+\log Q)$ points.

The conclusion at this one width is a positive uniform physical gap among **electric-neutral, coordinate-reflection-even** states on all sufficiently large even spatial cubes of all sufficiently fine meshes of the extraction. The conclusion includes an ordinary half-period trace bound of 72 there. In the conventions of [K39–40](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/local.md) this gives exponential decay for the ordinary correlations of bounded local gauge-invariant cylinders. In particular no small positive lower bound on the seven other zero-momentum reflection parities is assumed. The [one-line test](WILSON_SIGNED_CLOCKS.md#8-only-two-parities-need-a-weak-lower-bound-for-local-correlations) instead uses fewer nonzero momenta and two weak parity bounds.

**Alternative with one plane up to reflections.** Use only $\mathcal D$ in test 2, and add at $B$ one zero-momentum neutral test with energy at least $Q$ in the sector
$$
             (R_u,R_v,R_y)=(-,-,+),\qquad S=-1.                  \tag{1}
$$
The same conclusion holds. In both versions one can restrict the nonzero labels in test 2 to multiples of $2\ell$ in each component for any fixed integer $\ell\ge1$. In this version require $Q\ell^2$ in test 2. The divisibilities are imposed before the mesh limit.

The spectral inputs and the construction of a nontrivial continuum Yang–Mills limit remain open. In particular this comparison makes no assertion that the energies in test 2 grow quadratically at high momentum. The multiplier $\ell$ can simply be set to one.

## 2. Detecting an orbit with a nonnegative trigonometric polynomial

At finite mesh conjugate the transfer by its positive vacuum and divide by its Perron value. Use its reversible Markov operator $P_{\rm M}$, stationary law and one-step energy
$$
 \mathcal E(f)=\langle f,(I-P_{\rm M})f\rangle
                   =\tfrac12\mathbb E|f(X_1)-f(X_0)|^2 .
$$
Group actions on functions preserve this form. In particular the center flips act by substitution on functions and have order two on physical states. Denote by $\Delta>0$ a common lower bound on the one-step energies per squared norm in the tested spaces at $B$, with target $\ell^2\Delta$ for test 2. All estimates in the next two sections use just one mesh.

For a complex function $w$ in a single momentum and electric character put
$$
    L_k(w)=|w|\exp(2 i k\ell\arg w),\qquad
    F_k=\frac1{16}\sum_{g\in G}gL_k(w),\qquad k=0,1,\ldots,23 ,
$$
with value zero for $L_k(0)$. For $k\ge1$ the radial map is $2k\ell$-Lipschitz by the chord inequality $|z^j-z'^j|\le j|z-z'|$ on the unit circle and
$|a z-b z'|^2=(a-b)^2+ab|z-z'|^2$ for $a,b\ge0$. The doubled phase is neutral in every electric sector. If $w$ has nonzero momentum in the set being tested and none of $2k\ell p$ vanishes for $1\le k\le23$, then the $F_k$ for $k\ge1$ belong to test 2. Thus
$$
                   \Delta\|F_k\|_2^2\le4k^2\mathcal E(w).
$$

At each configuration expand the following sum over ordered pairs of group elements. Its pair kernel in the angle difference multiplied by $2\ell$ is the Fejér kernel
$24^{-1}|1+e^{i\theta}+\cdots+e^{23i\theta}|^2$. Every term is nonnegative. The diagonal alone gives the lower bound after integration
$$
          \|F_0\|_2^2+2\sum_{k=1}^{23}(1-k/24)\|F_k\|_2^2
                               \ge (24/16)\|w\|_2^2 .
$$
As $\|F_0\|_2\le\|w\|_2$ and $8\sum_{k=1}^{23}k^2(1-k/24)=9200$, we have
$$
            \boxed{\quad\mathcal E(w)\ge
                              \frac{\Delta}{18400}\|w\|_2^2.\quad}    \tag{2}
$$
This proof does not require a uniform bound on $w$. In particular it controls a whole orbit by testing its invariant combinations even if the original average cancels exactly.

## 3. A product with an exchanged function

Let $f$ be a unit eigenfunction of one electric and momentum character with one-step energy $d$. Write $\rho=d/\Delta$ and suppose $\rho<1/600000$. We show that its momentum must vanish, subject to the absence of the finite aliases specified below. By (2) its momentum cannot be nonzero in the tested set. It remains to consider $p=(a,b,c)$ outside that set, so in particular $a\ne b,-b$.

For the first version take $\Gamma=\langle R_u,R_v,R_y\rangle$, of order $h=8$. For the alternative take $\Gamma=\langle R_uR_v,R_y\rangle$, of order $h=4$. Define the pointwise root mean square
$$
                  A=\left(h^{-1}\sum_{g\in\Gamma}|gf|^2\right)^{1/2}.
$$
It has norm one, momentum zero and trivial electric character. The norm inequality in Euclidean space gives $\mathcal E(A)\le d$. Since $S$ normalizes $\Gamma$, the function $(A-SA)/2$ is $\Gamma$-invariant and exchange-odd. For $h=8$ it is in test 1 off constants. For $h=4$ it splits orthogonally into its $(+++)$ and $(--+)$ components, both exchange-odd, covered by test 1 and (1). In either case the projection costs no energy and
$$
              \|A-SA\|_2\le2\sqrt\rho,\qquad
              \|\min(A,SA)\|_2^2\ge1-2\sqrt\rho.                 \tag{3}
$$
The second estimate uses $\int |A^2-(SA)^2|\le\|A-SA\|_2\|A+SA\|_2$.

For two lists of nonnegative numbers, $\sum_{i,j}\min(x_i,y_j)\ge\min(\sum_i x_i,\sum_j y_j)$ by subadditivity of the truncation in either variable. Apply this with $x_g=|gf|^2$, $y_g=|Sgf|^2$. Averaging over $h^2$ ordered pairs, using invariance of the law and $S\Gamma S=\Gamma$, gives some $J=gS$ for $g\in\Gamma$ with
$$
             \|\min(|f|,|Jf|)\|_2^2\ge(1-2\sqrt\rho)/h .           \tag{4}
$$

Write the momentum of $Jf$ as $(\alpha b,\beta a,\eta c)$ with signs $\alpha,\beta,\eta$. Put $v=Jf$ if $\eta=-1$ and $v=\overline{Jf}$ if $\eta=+1$. Use the product
$$
       w=\min(|f|,|v|)\exp(i\arg f+i\arg v),
$$
zero when either input vanishes. At each fixed second input the map of the first is projection onto a closed disk followed by a rotation. The analogous fact holds at fixed first input. Consequently
$$
       \mathcal E(w)\le4d,\qquad \|w\|_2^2\ge(1-2\sqrt\rho)/h .
$$
This is a single electric character, with momentum
$$
                         (a-\eta\alpha b,b-\eta\beta a,0).
$$
It is nonzero by $a\ne\pm b$. It belongs to $\mathcal C$ in the first version. In the alternative $\alpha=\beta$, so it belongs to $\mathcal D$ as well. Now (2) implies
$$
                 4\cdot18400\,h\rho\ge1-2\sqrt\rho ,
$$
impossible since $h\le8$ and $\rho<1/600000$.

For precision about aliases, at $B$ every state of bounded scaled energy has a bounded centered integer momentum in each axis along refinement. This follows from [A182](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube) and [GBR1249–50](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md), applied with that axis as period and clock. The individual thermal probabilities have fixed positive lower bounds by the compact trace assumption. The integer $B$ and other spectator ratios are fixed before refinement. Thus for any fixed $\ell$ the finitely many sums, differences and multiples used in (2)–(4) cannot turn a nonzero centered vector into zero modulo the periods eventually. This requires no control on the Fourier support of an arbitrary product. The functions used in (2) have the exact indicated transformation laws.

With $n$ ticks per scaled unit, $n(1-e^{-E/n})\to E$ on bounded sets of scaled energies. Use $\Delta=(Q-\epsilon)/n$ for any $0<\epsilon<Q$ on sufficiently fine meshes, then let $\epsilon\downarrow0$. We have proved the two liminf bounds
$$
 \begin{split}
   G_{\rm moving}(B)&\ge Q/600000 &&\text{in all electric sectors},\\
   G^{0,+++}(B)&\ge Q/600000 &&\text{at all momenta}.
 \end{split}                                                       \tag{5}
$$
For the second line decompose first into zero and nonzero momentum, then impose the projections. At zero momentum test 1 applies.

## 4. The ordinary rank and pressure at the long period

At most 64 ordinary levels, counting the vacuum, can lie below $Q/600000$ at $B$. It suffices to prove the assertion at any strictly smaller bound. By (5) only momentum zero can occur. There are eight electric and eight coordinate reflection characters, simultaneously real on this space. For a unit real vector in a fixed pair of characters the modulus is covered by test 1 after removing its mean. Two orthogonal real states in that pair below the threshold would make the mean absolute value of every real unit combination at least $\sqrt{1-1/100}$ on fine meshes. Its angular average is at most $2\sqrt2/\pi$, using the integral of the absolute cosine and Cauchy–Schwarz. This contradicts the lower bound. The argument counts degeneracies and uses the full ordinary Hilbert space.

Put $D(s,v)=F(1,1,s,v)-sv\,p_2(1,1)$ and $h(s)=s[p_3(1,1,s)-p_2(1,1)]$ with the scaled pressures and bulk subtraction of [the neutral tube proof](WILSON_NEUTRAL_TUBES.md#2-projection-extraction-and-continuation). The 65th-level distance bound at this single shape gives
$$
                   B h(s)\le e^{-c_0 BQ}\qquad (B\le s\le3B).     \tag{6}
$$
Here are explicit changes to [its finite-rank step](WILSON_NEUTRAL_TUBES.md#3-a-long-aspect-estimate-tolerating-eight-low-levels) to specify why a finite number of unconstrained signs is harmless. Let $D_*=BQ$, $b_0=1/(4\cdot600000)$, $a_i(x)$ the ordered ordinary planar exponents at $Bx$ multiplied by $B$. Choose $J$ so large that $J/16$ exceeds six times every error constant $C$ in [the finite area comparison](WILSON_FINITE_AREA.md#1-a-local-assertion-with-errors) for $1\le m\le64$ on $[1,3]$, with strict slack. By increasing $C_B$ one can make $B h(B/2)$ and $D(Bx,B/2)$ at most $b_0 J^{-64} D_*/100$ for $1\le x\le3$, by $s h(s)\le P/4$ and the logarithmic square bound there. At $x=1$ the first exponent is nonnegative, the 65th is below $-b_0 D_*$. One of the 64 intervals $(b_0J^{-j},b_0J^{1-j}]$ for $j=1,\ldots,64$ is empty of the values $-a_i(1)/D_*$. Call it $(\lambda,J\lambda]$.

The [ordered comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#3-passage-to-individual-slopes) from $B/2$ changes the distances from $Bh(B/2)$ by factors between $1/5$ and 5. Hence the retained $m\le64$ exponents have absolute value at most $6\lambda D_*$ and the discarded ones are at most $-J\lambda D_*/6$ throughout $1\le x\le3$. Using the earlier clock $B/2$ bounds the discarded weight at clocks $Bt$, $1\le t\le3$, by $e^{-J\lambda D_*/16}$. Consequently the sums of $m$ exponentials satisfy the approximate exchange symmetry required in the finite area comparison, with $L=6\lambda D_*$. It follows that $a_1(x)=x a_1(1)+O(e^{-c_0 BQ})$ on this interval. Since $a_1$ is nonnegative and nonincreasing, comparison at 3 proves (6) after reducing $c_0$. All constants can be taken uniform in the finitely many ranks.

The rest of the pressure step uses exactly the projected [invariant grid](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) and its determinant bound. Namely take $g=\beta Q$ with fixed $0<\beta\le\min(1/4,c_0)$, $M=1+16P/g^2$. From the possible crossing of $\epsilon g$ after $1/4$ up to $11B$, the invariant comparison with test 3 gives gap at least $g$. Use $\epsilon$ chosen for $M$ in [the root potential bound](WILSON_ROOT_POTENTIAL.md). If $h(1/4)>\epsilon g$, (6) gives that crossing and the bound with $A=g/8$ and $T=gB$ gives $g/8\le C\sqrt M(1+\log M)^{5/2}$. This contradicts the pressure hypothesis for small $c_*$ and large $Q_*$. Thus the [vacuum tail](WILSON_VACUUM_TAIL.md) starts at $1/4$. It and [the two ordinary pressure comparisons](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect) give
$$
                             p_3(1,1,1)\le e^{-c Q}.              \tag{7}
$$

## 5. Local conclusion

Write $U^{0,+++}$ for the sum of the excited weights in the neutral three-reflection-even sector in ordinary Perron units. In scaled variables the earlier clock, (5) and the choice of $C_B$ give
$$
          U^{0,+++}(B;1,1,B)
           \le\exp[D(B,B/2)-BQ/(2\cdot600000)]\le e^{-c_1 BQ}.
$$
Grow all spatial lengths to $2B$ at clock $B$. By [K22](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/two.md#4-neutral-reflection-projections-in-every-length) the projected log partition is separately convex after the ordinary bulk subtraction. Its limiting slopes are bounded by the ordinary ones since the projected partition is at most the ordinary partition. As in [the neutral enlargement](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables), the original vacuum term and the increase in the bulk-subtracted log cost in total at most $8B^4p_3(1,1,1)$. The final vacuum subtraction can only decrease the log. Restoring physical units gives
$$
              U^{0,+++}(rB;2rB,2rB,2rB)\le e^{-c_2Q} .
$$
Here $B$ grows at most polynomially in $Q$. The same bound with slack holds at the corresponding rounded geometry on sufficiently fine original meshes. The single-geometry implication [K93](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md#6-returning-to-one-projected-thermal-test) now gives the asserted large-cube gap and ordinary trace bound. The bounded-cylinder result uses [K40](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/local.md) under its support and unit conventions. Extra control is needed for unbounded renormalized fields.

## 6. Checks

The [17 Lean lemmas](UnifiedTheory/Audit/WilsonPlaneOrbits.lean) include the finite Fejér identity for real Gram data, its numerical cost, the minimum inequality for two arbitrary lists and the final energy margins. The [rational and integer replay](scripts/wilson_plane_orbits.py) tests 256 pair contributions in a rational phase example, 14,325 pairs of ordered value lists up to permutation, and 33,712 exchanged momentum cases in a fixed label window. See the [record](data/wilson_plane_orbits.json). These checks do not formalize the transferred spectral estimates, the pressure argument or the continuum assumptions.

~~~sh
python3 -B scripts/wilson_plane_orbits.py
lake env lean UnifiedTheory/Audit/WilsonPlaneOrbits.lean
lake env lean scripts/CheckWilsonPlaneOrbits.lean
~~~

