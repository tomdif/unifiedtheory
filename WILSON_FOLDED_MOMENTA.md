# Carrying a whole set of transverse momenta down a long tube

24 December 2026 AST · Conditional proof for review · [Two time lengths](WILSON_TWO_LENGTH_FOLD.md) · [Dyadic summation](WILSON_DYADIC_MOMENTUM.md) · [Invariant comparisons](WILSON_INVARIANT_TUBES.md)

## 1. A criterion involving only zero-momentum energies

Assume the rectangular Wilson extraction, compatible meshes and positive transfers of [the invariant criterion](WILSON_INVARIANT_TUBES.md#1-statement), on all positive physical ratios. Use a fixed unit of physical length and integer widths $r\ge1$. In what follows lengths are in units of $r$ and eigenvalue gaps are multiplied by $r$. For spatial lengths $(1,1,s)$ on $(u,v,y)$ let $G_0(s)$ be the gap from the ordinary Perron value in the **electric-neutral space at zero momentum with all reflection parities included**, vacuum removed once. Use liminf gaps on the compatible meshes.

There are absolute $Q_*,c_*,c>0$ for which the following implication holds. Require
$$
 P=1+Y(1/8;1,1,1),\qquad Q\ge Q_*,\qquad
                 P\le c_* Q^4/(1+\log Q)^5.                       \tag{1}
$$
Here $Y$ is the ordinary log thermal trace in Perron units. Set
$$
 \begin{split}
    n_0&=8\lceil5\log_2 Q\rceil,\qquad
    n_{j+1}=8\lceil3 n_j/16\rceil,\qquad S_j=2^{n_j},\\
    J&=\min\{j:n_j\ge Q^{11}\},\qquad B=S_J,\\
    R&=P(1+\lceil\log_2(BQ)\rceil),\qquad
    a=\lceil B+10^8 RB\rceil,\qquad A=\lceil32 QB^2\rceil .
 \end{split}                                                       \tag{2}
$$
Use the following finite tests.

1. At $S_0,\ldots,S_J$ and the arithmetic midpoints of consecutive lengths, require $G_0\ge Q$.
2. At $2a,2A$ require the same gap $Q$ only on states even under all three site reflections.
3. Use the [invariant grid through $11B$](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) with the seven additional lengths $B/8,B/4,B/2,B,2B,4B,8B$. Require $Q$ in the even subspace also invariant under exchange of the two short axes, again at zero momentum and neutral.

Then the three-period vacuum pressure above infinite-volume bulk, in scaled units, satisfies
$$
                  p_3(1,1,1/2)\le e^{-cQ}.                        \tag{3}
$$
The first test uses only $O(1+\log Q)$ lengths. With the stated choice of $B$, the grid in the third test can be much larger, $O(Q^{11})$. This is an existence criterion and the aspects in (2) are extremely large.

The tests also give a **neutral mass gap**. In fact, the same argument gives for some absolute $c_2>0$
$$
                        G_0(1)\ge c_2 Q^{-39}.                     \tag{4}
$$
For example take $r\to\infty,\ Q=K\sqrt r(1+\log r)^{5/4}$ with $K$ sufficiently large for the reference pressure bound. If the tests hold along such a sequence, (3) and (4) yield the neutral gap on all sufficiently large spatial cubes of all sufficiently fine meshes of this extraction. This uses just one successful choice with slack. The result includes the ordinary half-period trace bound and the conditional local consequence described in [the neutral comparison](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables).

The new part is the implication from test 1 alone to a weak gap on **all** neutral states with $p_y=0$ at $B$. It uses no growth assumption on the individual momentum labels and no short-length growth rate. The earlier [reference momentum criterion](WILSON_MOMENTUM_RETURN.md) uses substantially shorter tubes under its extra hypothesis. We do not have the energy tests for the refining Wilson law. This reduction also leaves the construction of continuum fields open.

## 2. A positive integral bounding every Fourier coefficient

Retain the planar subtraction, putting
$$
     h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
     D(s,t)=F(1,1,s,t)-stp_2(1,1)=t h(s)+Y(t;1,1,s).
$$
The [ordinary comparisons](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle) give
$$
        0\le s h(s)\le P/4\quad(s\ge1/8),\qquad
        D(s,s)\le2P+(P/2)\log s\quad(s\ge1).
$$
At clock $t$ on the tube of length $s$, close the **neutral** trace by the reflection $R_y$ and by translation through fractions $\alpha\in\mathbb T^2$ along the two short axes. Denote the partition, with the same subtractions, by $K(t,s;\alpha)$ and its Fourier coefficients by $K_p(t,s)$, $p\in\mathbb Z^2$. These are partitions, without taking logs. We claim for $z=(x+y)/2$ that
$$
 \boxed{\quad
 |K_p(t,x)-K_p(t,y)|^2
 \ \le\ [K_0(t,x)+K_0(t,y)-2K_0(t,z)]\,
        [K_0(t,x)+K_0(t,y)+2K_0(t,z)] .\quad}                     \tag{5}
$$
In particular only the **zero** coefficient on the right has to be estimated. No bound on the displacement of the vacuum exponent under a spatial shear is required.

First fix a lattice and a transverse translation. In the reading with $y$ as time the folded partition is a positive sum of exponentials of $s$, including both subtractions in the exponents. Indeed use [the orientation-reversing fold](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable) with the same chosen transverse translation at both joins. Use the sheet coordinates $y=w,-w$ with unchanged $u,v$ in the two strips. A step across either join uses that translation. The tangential data at each end consist of the very same Haar array duplicated on the two strips, including the joining links. The transverse seam signs are identical at the two joins and part of the spatial action. The bit in the reflected direction flips one joining seam at one endpoint. This is a unitary involution $\Omega$ commuting with the positive doubled transfer $S$ on physical states. Indeed the seam crosses the strips once around the doubled spatial cycle, so every plaquette has even intersection with it. Vertex gauges identify equivalent seams. Averaging the bit therefore inserts $(1+\Omega)/2$ between the common endpoint vector and $S^{s/2}$. The coefficients are nonnegative. Average the four transverse seam choices afterwards. The possibly singular endpoint functionals may first absorb one transfer on both ends. The spatial quotient may be skew with total translation $2\alpha$. It stays fixed as $s$ varies.

For a fixed translation write this folded sum as $\sum_i c_i e^{s\lambda_i}$ with $c_i\ge0$, suppressing the dependence on the translation and on $t$. Integrate over translations with probability Haar, which at a regulator is a finite average. In the expression for the difference of Fourier coefficients factor
$$
    e^{x\lambda_i}-e^{y\lambda_i}
       =(e^{x\lambda_i/2}-e^{y\lambda_i/2})
        (e^{x\lambda_i/2}+e^{y\lambda_i/2}) .
$$
Apply Cauchy–Schwarz to the positive joint sum and absorb the character in one factor. This proves (5) on the lattice. In particular a comparison at three fixed lengths suffices. There is no need to extract eigenvalue branches depending on $\alpha$.

To pass to the limit, take common meshes with all the fixed lengths and midpoints compatible and with the usual growing divisibilities. In the original time reading $K_p$ projects onto the precise transverse label $p$ and has signs from $R_y$. Longitudinal momentum must be zero or the angle $\pi$. The latter cannot occur at bounded energy by [GBR1250](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md). The [integer lift](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube) holds in each direction since each fixed geometry has positive ratios, however large. At every fixed clock, the tail beyond an energy cutoff vanishes uniformly as that cutoff goes to infinity by the earlier ordinary trace. Take simultaneous subsequences for the signed levels. This proves (5) with
$$
      e^{-t h(s)}K_p(t,s)
        =\sum_{i:\,{\rm neutral},\ p_\perp=p,\ p_y=0}
                          \sigma_i e^{-t E_i(s)},\qquad \sigma_i=\pm1 , \tag{6}
$$
where $E_i(s)$ is the excitation energy and $\sigma_i$ the site parity under $R_y$. The vacuum term in $K_0$ has sign $+1$.


## 3. Low states cannot cancel at a fixed momentum

Suppose $G_0(s)\ge Q$. In each fixed momentum space with a fixed electric character there is at most one level, counted with multiplicity, of energy $<Q/9$. We include the proof to address complex translation characters.

At finite mesh divide the transfer by its positive eigenvalue and conjugate by its positive ground vector to get a reversible Markov operator. Let $\pi$ be the stationary probability and $\mathcal E$ the Dirichlet form over one tick. Let $\Delta$ be the gap for this form on neutral functions invariant under translations. For a unit vector $f$ of specified momentum and center character, $|f|$ belongs to that space, so
$$
                  (\mathbb E_\pi|f|)^2\ge1-\mathcal E(f)/\Delta .
$$
If two orthonormal eigenvectors $f,g$ in the given character had one-step energies below $\Delta/9$, all unit combinations $a f+b g$ would have mean absolute value greater than $\sqrt8/3$. Average over a Haar unit vector $(a,b)$ in $\mathbb C^2$. At a fixed configuration the average is $(2/3)\sqrt{|f|^2+|g|^2}$ since $|a|^2$ is uniform on $[0,1]$. Its integral is at most $\sqrt8/3$, a contradiction. Use $N(1-e^{-E/N})\to E$ for $N$ ticks per scaled unit and strict thresholds to get the stated bound.

This rules out cancellation of the single lowest term in (6) by another very low term of opposite sign. It uses all parities in test 1.

## 4. Passing a list of labels to a shorter tube

Put $S=S_j,\ L=S_{j+1}$ and $t=t_j=S^{7/8}$. Thus
$$
               S^{3/2}\le L\le256S^{3/2},\qquad S\ge Q^{40}.
$$
For any $s\in[S,L]$ the ordinary bounds after exchanging the two long directions give
$$
 \begin{split}
     t h(s)&\le P/(4 S^{1/8})\le 1/(4Q),\\
     D(s,t/2)&\le P s/(2t)+2P+(P/2)\log t\le Qt/100 .
 \end{split}                                                       \tag{7}
$$
For the second inequality use $P L/(Q t^2)\le256 Q^3 S^{-1/4}$ and increase $Q_*$. The reference trace used here has $t/2\ge1$. The bound follows since the thermal log at clock $s$ on length $t/2$ is at most its value at clock $t/2$.

At $s=S,L,(S+L)/2$ the contribution in (6), before dividing by $e^{t h(s)}$, of all energies at least $Q/9$ is bounded in absolute value by
$$
   \exp\{t h(s)/2+D(s,t/2)-tQ/18\}\le e^{-t Q/30}.
$$
Consequently $|K_0(t,s)-1|\le1/Q$ for large $Q$, uniformly in the choice of step. Equation (5) yields
$$
                    |K_p(t,S)-K_p(t,L)|\le\sqrt{32/Q}             \tag{8}
$$
for **every** label, however large.

If a neutral state at $p_y=0$, $p_\perp=p$ has $tE(L)\le1/4$, the uniqueness in §3 gives $|K_p(t,L)|\ge e^{-1/4}-e^{-tQ/30}$. For sufficiently large $Q$ the lower bound minus the right side of (8) is greater than $1/2$. At $S$ there must therefore be a state at the same transverse momentum and zero longitudinal momentum with $tE(S)\le1$, since otherwise (6) and the tail estimate give at most $e^{1/(4Q)-1}+e^{-tQ/30}<1/2$. In the next step towards the short tube,
$$
                   t_{j-1}/t_j\le S_{j-1}^{-7/16}<1/4 .
$$
Thus the input condition is restored, with no accumulated loss over the number of steps. No tracking of an individual analytic level or choice of a common sign between steps is used.

In particular, the number of distinct transverse labels of neutral states at $p_y=0$ with $E(B)\le1/(4t_{J-1})$ is at most
$$
  \exp\{1+D(S_0,t_0)\}
       \le \exp\{1+ C P(S_0^{1/8}+1+\log S_0)\}\le e^{C' Q^9}.      \tag{9}
$$
Indeed every such label survives through $E(S_0)\le 1/t_0$, with thermal weight at least $e^{-1}$ in Perron units. For the ordinary sum use the exchanged bound of (7) at $t_0$ and $S_0\le256Q^{40}$. All these arguments involve finite lists at each fixed $Q$, and further common extraction is harmless.

## 5. The weak moving gap follows

We claim that at $B$ the neutral gap with $p_y=0$ is at least $1000/B$ in scaled units. Otherwise there would be a limiting state through that energy with a fixed **nonzero** transverse label $p$, by the integer lift and test 1. For each integer $1\le j\le\lfloor B^{1/10}\rfloor$ take the radial harmonic $|f|e^{ij\arg f}$ of its approximating eigenvectors at the regulator. This unit function is neutral and has momentum $(jp,0)$. The one-tick Dirichlet form increases by at most $j^2$ by [the chord comparison](WILSON_MOMENTUM_RETURN.md#4-creating-many-labeled-states-from-one). The variational principle gives a state with this label through energy $1000j^2/B$ in the limit. The finite list of labels is distinct for all sufficiently fine meshes. Because $t_{J-1}\le B^{7/12}$, for every one of these states
$$
               t_{J-1}E(B)\le1000 B^{7/12+1/5-1}
                              =1000 B^{-13/60}<1/4 .
$$
But $\lfloor B^{1/10}\rfloor>e^{C'Q^9}$ for large $Q$ by $\log_2 B\ge Q^{11}$. This contradicts (9).

## 6. Using very long aspects only to obtain the vacuum estimate

Use [§§2–5 of the two-length proof](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions) with $\delta=1/B$. We are using a larger $B$ than in that statement and a smaller $\delta$ than its bound for returning the gap to the cube. We spell out which estimates survive.

* By (2), $\log B=O(Q^{11})$, so $R=O(Q^{15})$ and $QB\ge10^{60}R,\ Q\delta B^2=QB\ge10^{60}P R$ for sufficiently large $Q$. The $p_y=0$ gap directly exceeds $\delta$ by §5. The first comparison at clock $a$ needs only these budget inequalities and $1/\delta\le QB^2$. It gives $h(B)\le e^{-10^5 R}$.
* The seven dyadic tests give the same isolation disk, whence $h(B/2)\le e^{-1000R}\le10^{-8}/B$. This step uses $\log B\le R$. At clock $A$ the two readings give $B h(s)\le e^{-QB/64}$ for $s\ge B$. The folded endpoints at these two clocks have **no** transverse translation inserted. They use precisely the ordinary tests 2, as in the two-length proof.
* Use the invariant grid and the [root potential estimate](WILSON_ROOT_POTENTIAL.md) with $g=\beta Q$, $T=gB$, and the left-length parameter $g/8$. That estimate and the [vacuum tail](WILSON_VACUUM_TAIL.md) impose no upper bound on $T$ in terms of $Q$. As in [the invariant proof, §5](WILSON_INVARIANT_TUBES.md#5-the-two-transfers-back-to-the-cube), the earlier crossing is excluded by (1), and $h(1/2)\le Cg e^{-c_1g}$. In [the pressure comparison](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect) the quantity bounded by $(32/9)h(1/2)$ is already $p_3(1,1,1/2)$. This proves (3).

At this point discard the long tube. Instead return from the **shortest** length in test 1. Apply [the ordered comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples) to the neutral zero-momentum sector, with left endpoint $1/2$. Use a fixed sufficiently large common translation modulus at $S_0$ and factorization of the ordinary determinant. The enlarged sector contains the actual zero-momentum sector on the unit cube. The result is
$$
        G_0(1)\ge Q/(2S_0-1)-h(1/2)
                   \ge Q^{-39}/1024
$$
for large $Q$, by $S_0\le256Q^{40}$ and the bound just proved on $h(1/2)$. This proves (4). Apply [the dyadic proof with the product bound](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) with $H=cQ$ and $W=2+P+Q$. All hypotheses there now follow, including $G_0(1)\ge e^{-H/20}$. This completes the conditional implication without an extra gap test on the unit cube or a uniform short-length growth bound.

## 7. Checks

The [control script](scripts/wilson_folded_momenta.py) tags every oriented link by an independent symbol and every seam by a binary variable. Up to cyclic rotations and reversal with inversion, the two multisets of plaquette words agreed with their weights and sign masks on 56 geometries with 96,156 original plaquettes. The [record](data/wilson_folded_momenta.json) also covers six length schedules by their binary logarithms. These are finite checks. The argument for general sizes and the extraction is analytic.
The [24 Lean deductions](UnifiedTheory/Audit/WilsonFoldedMomenta.lean) include the midpoint variation, real overlap estimates for a complex two-dimensional eigenspace, the exponent budgets and six product estimates for [§8 of the dyadic proof](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion). The [axiom check](scripts/CheckWilsonFoldedMomenta.lean) reports only the standard axioms. These checks do not formalize the Wilson transfer argument.
