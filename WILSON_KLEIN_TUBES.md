# A long tube with only one line of momenta

24 December 2026 AST · Conditional proof for review · [Invariant tube tests](WILSON_INVARIANT_TUBES.md) · [Reflected closing](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/klein.md) · [Compression of momentum](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/momentum.md)

## 1. Result

Use the positive rectangular extraction and compatible meshes of [the invariant criterion, §§1–3](WILSON_INVARIANT_TUBES.md). Use length unit $r$ and multiply energies by $r$. Denote the spatial coordinates by $u,v,y$ of lengths $1,1,s$. Keep
$$
 \begin{split}
 P&=1+Y(r/8;r,r,r),\qquad
 B=\left\lceil C_B(1+P/Q)[1+\log(1+P/Q)]\right\rceil,\\
 Q&\ge Q_*,\qquad P\le c_*Q^4/(1+\log Q)^5 .
 \end{split}
$$
Take $C_B,Q_*$ sufficiently large and $c_*$ sufficiently small. Here $Y$ is the ordinary log trace in Perron units with physical lengths in its arguments. Write $G_{\rm line}(s)$ for the first logarithmic gap in the **electric-neutral** space with
$$
                    p_y=p_v=0,\qquad p_u\ \text{arbitrary}.
$$
Use the liminf on the compatible meshes. There is no restriction on the three site parities. All-zero momentum states are included. At nonzero $p_u$ one can even test just the combination with parity $+1$ under $R_u$ since reflection pairs the $p_u,-p_u$ eigenspaces and the exceptional momentum $\pi$ cannot stay at bounded energy. Section 6 gives a further reduction to the trivial spatial point-group representation at nonzero momentum.

The following tests suffice at a single sufficiently large width for a uniform positive neutral gap on all sufficiently large cubes,
$$
       \boxed{\qquad G_{\rm line}(B)\ge Q,\qquad
                  G^{\rm inv}(s)\ge Q\quad (s\in\mathcal S).\qquad}      \tag{1}
$$
The invariant sector, with translations, three center flips, three site reflections and the exchange of $u,v$, and the two choices of grid are as in [§4 of the invariant criterion](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples), with adjusted absolute constants. The count is $O(1+P/Q+\log B)$, or $O(1+\log Q)$ given the pressure crossing there. In particular no gap outside zero longitudinal momentum is assumed on **any** tube.

There is an absolute $C$ such that with $t=C B(1+P/Q)$ we get
$$
          p_3(1,1,1)\le e^{-cQ},\qquad
           U^0(rt;2rt,2rt,2rt)\le e^{-cQ}.                          \tag{2}
$$
Here $p_3$ uses the scaled units, $U^0$ is the neutral excited trace in Perron units at physical lengths. As before the pressure estimate $P\le 1+C_0 r^2$ allows $Q=K\sqrt r(1+\log r)^{5/4}$. The gap tests in physical units can therefore tend to zero. This result leaves the actual spectral lower bounds, continuum pressure control and identification of the physical theory open.

## 2. From one momentum line to the plane at the pivot

Write $G_y(s)$ for the neutral gap with only $p_y=0$. We claim
$$
                              G_y(B)\ge Q/100 .                     \tag{3}
$$
Use the finite-mesh argument underlying [K47–48](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/momentum.md#1-compression-to-sign-momenta). We give its application since the two short sides and the long side have different roles.

On a cut use the Markov operator obtained by dividing by the Perron eigenvalue and conjugating by its positive vector. Denote its stationary measure by $\pi$, and its one-step Dirichlet form by $\mathcal E$. Write $\Delta$ for the gap of $I-P_{\rm Markov}$ on the tested line, including the vacuum only as the reference. By exchange of $u,v$ the other line has the same gap. Let $f$ be a complex unit eigenvector of energy $d$ for $I-P_{\rm Markov}$ with $p_y=0$ and a definite momentum and neutral character. Its modulus is on the line and the Dirichlet form contracts under taking modulus. Hence
$$
        \|\,|f|-1\|_2^2\le2d/\Delta,\qquad
   w=f/\max(1,|f|),\qquad \mathcal E(w)\le d .
$$
The first bound follows from $1-(\mathbb E|f|)^2\le d/\Delta$. The radial clip contracts complex distances and preserves the characters. For $i=u,v$ put $z=w\overline{R_i w}$. It has momentum $2p_i$ in axis $i$ and zero on the other two axes. It is neutral and
$$
       \mathcal E(z)\le4d,\qquad
                  \|z\|_2\ge1-2\sqrt{2d/\Delta}.                    \tag{4}
$$
Use the product difference on a stationary step and $1-|z|\le (1-|w|)+(1-|R_i w|)$. If $d<\Delta/100$, any nonzero $2p_i$ makes $z$ orthogonal to constants on a tested line, contradicting (4).

The only residues left in either transverse direction are zero and the half-period frequency $\pi$ in angular tick units. At every fixed geometry under consideration [GBR1250](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) excludes $\pi$ for all states of bounded scaled energy on sufficiently fine meshes. Indeed the clock equal to that spatial length gives each such state a fixed positive minimum thermal weight by the ordinary compact bounds. The two spectator ratios are fixed and positive. Thus a sequence violating (3) would have only zero momenta eventually and would itself lie on the tested line. To convert (4), if the fine step has length $1/n$, $n(1-e^{-E/n})\to E$ for bounded scaled energies $E$. For a lower bound, use any strictly smaller fixed bound and then take its supremum. This proves (3), including when the tested gap tends to infinity.

## 3. A reflected trace determines the long-period pressure

Notation for the ordinary planar subtraction is
$$
    h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
    D(s,a)=F(1,1,s,a)-as p_2(1,1).
$$
Here $F$ has the ordinary bulk removed. Denote by $K(a,s)$ the **partition** in this normalization with clock $x$ of length $a$, projected onto the electric-neutral sector and closed by the site reflection $R_y$. We will use just $a=B/2$ and $s=B/4,B/2,B$. All estimates with $h,D$ are after extraction. The comparisons can be made on the original compatible meshes and then passed to those limits.

### 3.1. The two readings

In the time trace only $p_y=0,\pi$ contribute since $R_y$ exchanges opposite momenta. This leaves signs of parities on the retained levels. The vacuum contributes positively. At $s=B/2,B$ the gap of every retained excited state in the limit is at least $q=Q/500$. Indeed (3) handles $B$. For $B/2$ apply the ordered gap comparison [equation (6)](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with left endpoint $B/4$ and ratio $1/3$,
$$
           G_y(B/2)\ \ge\ G_y(B)/3-(2/3)h(B/4).
$$
For precision the inequality with $G_y(B)$ on the right may always use $Q/100$ in its place. On each common refinement first restrict the longitudinal translations to the shift by $1/m$ of the spatial circle. Choose fixed $m$ large enough at $B$ to capture only zero momentum below energy $2Q$, by [A182](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube). The comparison holds for this larger space by determinant factorization as there, with no point symmetries or transverse translations required. The actual zero momentum space at $B/2$ is contained in that space. Use $h(B/4)\le P/B$ and large $C_B$. The $\pi$ states with bounded energy are again excluded by GBR1250.

In the other reading the **same ordinary neutral, zero longitudinal momentum gap** at $B$ controls the spectral remainder. The needed finite identity, before subtractions and in tick lengths, is
$$
                K_{\rm raw}(a,s)=\sum_i c_i\,\lambda_i^{s/2},
                             \qquad c_i\ge0 .                       \tag{5}
$$
The $\lambda_i$ are eigenvalues of the ordinary transfer with spatial lengths $(1,1,2a)$ in scaled notation, restricted to electric neutrality and $p_x=0$ on the doubled axis. The coefficients do not depend on $s$.

Here is the restriction in (5). Use [K3, K6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/klein.md#3-reading-the-reflected-length). Fold the $y$ circle about its two fixed planes. The two sheets give consecutive $x$ strips. At both ends the tangential wall consists of one Haar array duplicated, including the links crossing both joins. For each choice of the two transverse electric bits, the same transverse seam signs occur on both $x$ joins. Remove them by flipping those transverse seams **on the second strip only**, on every wall. This leaves the ordinary doubled transfer. The seam cochains are flat within the strip and the changed tangential prices are precisely the two joining stacks. The endpoint arrays now obey
$$
            V(x+a,u,v;e)=\eta(e)\,V(x,u,v;e),
$$
with $\eta$ the selected transverse seam cochain independent of $x$ and equal to $+1$ on $x$ links. The relation is consistent in both directions since $\eta^2=1$. These endpoint laws are invariant under every $x$ translation, which permutes the pairs and may multiply the independent Haar choices by fixed signs. They are also invariant under both transverse center flips, which act on the two partners together. Averaging the original $y$ electric bit projects each endpoint by $(1+\Omega_x)/2$ for the $x$ seam of the doubled wall. This projection commutes on physical states with translations since different seam representatives differ by a vertex gauge. Consequently all three neutral conditions and $p_x=0$ hold on the endpoint functionals after gauge projection. Pairing each such endpoint with itself proves (5), with the four transverse choices averaged. Singular measures cause no spectral assumption since one positive transfer on each end gives square-integrable functions. The folded four-volume and the area $as$ for the planar subtraction agree with the original ones.

### 3.2. Eliminating the endpoint coefficient

For an arbitrarily small fixed $\xi>0$, increasing $C_B$ gives
$$
    D(s,v)\le\xi QB\quad(B/4\le s,v\le B),\qquad
                              B h(B/4)\le \xi QB .                 \tag{6}
$$
Indeed $D(s,v)/(sv)$ is nonincreasing in either argument and $D(B/4,B/4)\le 2P+(P/2)\log(B/4)$ by [the square comparison](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle). Take $\xi<10^{-5}$ and allow a further decrease. We may suppose $B\ge4$.

Take $a=B/2$. In the first reading at $s=B/2,B$ the signed remainder after subtracting the vacuum has absolute value at most
$$
            \exp\{D(s,B/4)-(B/4)(q-h(s))\}\le e^{-c QB}.           \tag{7}
$$
Use the full ordinary earlier clock for its absolute weights. In (5) at these same $s$, the positive remainder is at most
$$
           \exp\{D(B/4,B/2)-(s/2-B/8)(q-h(B))\}\le e^{-c QB}.      \tag{8}
$$
Indeed the earlier folded sum at $s=B/4$ is $K(B/2,B/4)$, bounded above by the ordinary partition in the first reading. This step requires no gap at $B/4$. The displayed bounds are limiting bounds, using liminf gaps. One can also lose a fixed factor in $q$ on the meshes.

Write $A$ for the nonnegative coefficient of the folded vacuum. It is bounded along the meshes by (5) at $B/4$ and convergence of the ordinary leading exponent. Pass to a convergent subsequence if needed. Thus
$$
            e^{(B/2)h(s)}= A\,e^{(s/2)h(B)}+O(e^{-c QB})
                           \quad(s=B/2,B).                         \tag{9}
$$
At $s=B$ the two exponents coincide. Since $h(B)\ge0$ this gives
$|A-1|\le C e^{-cQB} e^{-(B/2)h(B)}$. At $s=B/2$ it follows that
$$
  0\le (B/4)h(B/2)
        \le e^{(B/2)h(B/2)}-e^{(B/4)h(B)}
        \le C e^{-c QB}.
$$
The lower bound uses $h(B)\le h(B/2)$ and $e^d-1\ge d$ for $d\ge0$. In particular, for an absolute $c_0>0$,
$$
              \boxed{ \quad B h(s)\le e^{-c_0 QB}\quad(s\ge B/2).\quad}       \tag{10}
$$
This derivation uses two reflected lengths. It avoids a finite-rank hypothesis on the full low spectrum and the polynomial identity argument of the [finite area comparison](WILSON_FINITE_AREA.md).

## 4. Transport to the unit cube

Equation (10) supplies the only long-period input in [§§4–5 of the invariant criterion](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples). For clarity, choose $g=\beta Q$ for a sufficiently small absolute $\beta\le\min(1/4,c_0)$, fix $M=1+16P/g^2$, and take $\epsilon$ from the [root potential bound](WILSON_ROOT_POTENTIAL.md) for $M$. Either $h(1/4)\le\epsilon g$ and $s_0=1/4$, or there is a crossing $h(s_0)=\epsilon g$ before $B$. The same grid construction and projected comparison supply a real gap at least $g$ through $s_0+10B$. In the second case use $H(x)=h(s_0+x/g)/g$, $A_{\rm left}=g/8$, $T=g B$. Equation (10) implies $H\le e^{-T/4}$ on $[T,2T]$. The root potential bound would give
$$
    g/8\le C\sqrt M(1+\log M)^{5/2}
       \le C'[(1+\log Q)^{5/2}+\sqrt{c_*}\,Q/\beta] .
$$
This is impossible for sufficiently small $c_*$ and large $Q_*$. From the first case the [vacuum tail](WILSON_VACUUM_TAIL.md) and two ordinary pressure comparisons yield
$$
                 h(1/2)\le e^{-c Q},\qquad
                    p_3(1,1,1)\le (32/9)h(1/2).
$$

Apply the comparison of §3.1 once more to the zero longitudinal momentum projection, from $B$ down to $1$ with left endpoint $1/2$. Since $B$ is at most polynomial in $Q$, (3) gives
$$
             G_y(1)\ge \frac{Q}{100(2B-1)}-h(1/2)
                                      \ge\frac{Q}{400B}.           \tag{11}
$$
On the unit cube every axis can now play the role of $y$. The full neutral gap there satisfies
$$
                       G^0(1)\ge\frac{Q}{40000B}.                  \tag{12}
$$
For any hypothetical lower neutral energy, simultaneously diagonalize the translations. Repeat (4) with $\Delta$ the gap of $I-P_{\rm Markov}$ at zero component on one axis, equal for all three choices. The modulus is in this space. The product supported in axis $i$ has zero component on either of the other axes, so every $2p_i$ must vanish. Exclude the half-period residues as in §2. This puts the original state in the tested space, proving (12). One may apply this reasoning on any further mesh subsequence so that the inequalities apply as liminf statements.

## 5. The final enlargement

At clock $t=C B(1+P/Q)$ on the unit cube use the earlier clock $1/8$ and (12). For example $C=160000$ gives
$$
           U^0(t;1,1,1)\le
                \exp\{P-(t-1/8)Q/(40000 B)\}\le e^{-Q}.
$$
Grow the spatial periods at that clock to $2t$, using separate convexity of the neutral log with ordinary bulk subtraction as in [§5 of the neutral argument](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). The initial vacuum and all slope costs together are at most $8t^4 p_3(1,1,1)$. Since $t$ is polynomial in $Q$ this proves (2). Compared with using the entire neutral sector at the long tube, this proof allows a longer clock to compensate for the loss in (11).

Restore physical units. At clock the nearest integer to $rt$ in ticks and spatial sides twice that integer, convergence at this one geometry gives the small neutral trace required in [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) on every sufficiently fine mesh of the extraction. A further subsequence yielding a different limit for this trace would obey the same proof. The neutral gap on all cubes of side at least $4A_0rt$ is consequently at least $|\log(0.49)|/(2A_0rt)$ with the constant of N10. The [ordinary half-clock trace bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/center.md#3-two-sufficient-finite-tests) and the conditional [local consequence](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/local.md) apply as before. Possible very light nonlocal charged states are still allowed.

## 6. Optional smaller test at nonzero momentum

At $B$ it suffices to test the following two neutral subspaces with gap $Q$.

* Include the entire zero-momentum sector.
* In the direct sum over nonzero momenta on the two short coordinate axes, retain only the simultaneous invariants of $R_u,R_v,R_y$ and the exchange $u\leftrightarrow v$.

This implies the first hypothesis in (1) with $Q/100$ in place of $Q$. Increase $C_B,Q_*$ and decrease the fixed gap fractions and $c_*$ accordingly. The same order of clock and the two grid counts hold. To prove it, take a putative low eigenvector on the $u$ line at nonzero momentum, also in definite parities under $R_v,R_y$. Its modulus belongs to the first tested space. Form $z=w\overline{R_u w}$ from §2 with $\Delta$ now the minimum of the gaps for the two tests. It is fixed by $R_v,R_y$. The four images
$$
           z,\quad R_u z,\quad S z,\quad S R_u z,\qquad S:u\leftrightarrow v
$$
have pairwise distinct momenta, since GBR1250 excludes $4p_u=0$ for a bounded-energy sequence with $p_u\ne0$. Thus they are orthogonal also for the Dirichlet form. Their sum is nonzero by (4), invariant under the specified point group, and has the same Rayleigh quotient as $z$. This contradicts the second test if $d<\Delta/100$. This argument retains every parity at momentum zero, where distinctness would fail.

## 7. Scope of the formal checks

The [Lean file](UnifiedTheory/Audit/WilsonKleinTubes.lean) includes 19 finite lemmas with an [axiom replay](scripts/CheckWilsonKleinTubes.lean). They cover determinant factorization as a root inclusion, two sample inequalities, the product and gap constants, both spectral remainder budgets, elimination of the endpoint coefficient, the cube comparison and the clock choice. The transfer and gluing identities, complex analysis, Markov spectral inputs and amplification remain mathematical arguments for review.
