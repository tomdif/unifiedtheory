# Returning a slow moving state to one reference cube

24 December 2026 AST · Conditional proof for review · [Two time lengths](WILSON_TWO_LENGTH_FOLD.md) · [Comparison for marked branches](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_labels.md) · [Lean deductions](UnifiedTheory/Audit/WilsonMomentumReturn.lean)

## 1. Only zero-momentum gap tests, with a kinematic condition

Work on one rectangular extraction as in [the two-length argument](WILSON_TWO_LENGTH_FOLD.md), with compact real bounds for **all positive ratios**. Fix one reference spatial cube of positive physical side, using its side as the length unit. Use a compatible common extraction also for the translation labels. The widths $r$ below are positive integer multiples of the unit. The tick count for the unit can be taken as in [A178](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#1-a-cube-statement) with the slowly growing factor times any fixed integer still below the power of two eventually.

Let $p$ be the **integer** momentum index in one specified coordinate of the reference cube. Let $M(E)$ be the maximum of $|p|$ through excitation energy $E$ there, in the ordinary spectrum. Compactness and the integer lift give finiteness at each fixed $E$. Consider the additional hypothesis
$$
                    \log(2+M(E))=o(E^{1/10})\quad(E\to\infty).          \tag{1}
$$
For example any polynomial bound on the momentum in terms of energy suffices. This is a condition about the spectrum on a single fixed cube. No rate uniform in the physical volume is needed. Under (1), take
$$
             Q\to\infty,\qquad 1\le r\le C Q^2,\qquad P\le Q^4,
             \qquad \delta=e^{-\sigma Q}
$$
with any fixed $\sigma>0$, $P=1+Y(r/8;r,r,r)$, and $B$ as in [the two-length comparison](WILSON_TWO_LENGTH_FOLD.md#1-sufficient-conditions). Then at spatial lengths $(r,r,rB)$ the liminf of the gap, scaled by $r$, on **all nonzero momenta** in **all electric sectors** exceeds $200\delta$ for all sufficiently large $Q$.

Consequently one may use just the following gap hypotheses of that comparison, with its stronger pressure requirement and sufficiently small $\sigma$.

* At $B$ test zero momentum, neutral, all parities at $200\delta$.
* At $2a,2A$ test zero momentum, neutral and even under the three site reflections at $Q$.
* On the remaining invariant grid test the same even sector with the short-axis exchange also imposed at $Q$.

These yield the same large-volume neutral gap and local conclusion as there. For instance one can use the choice $Q=K\sqrt r(1+\log r)^{5/4}$ with the reference pressure hypothesis and $K$ large. If only unmarked limiting data are fixed, require (1) on the relevant common labeled extractions. In §5 we give sufficient conditions involving just one translation trace. Neither (1) nor the zero-momentum gap hypotheses have been proved here for the refining Wilson law.

## 2. A logarithmic cost for a long aspect

Consider first the scaled spatial lengths $(1,1,s)$, $1\le s\le B$. Fix a marked transfer level at $B$ with scaled excitation energy $e_B$. Put $L=1+\log B$, and suppose $B\ge16$. Then there is a level with the **same momentum indices** at $(1,1,1)$ with scaled excitation energy
$$
                        e_1\le 6B e_B+2P L^2 .                     \tag{2}
$$
The term independent of $e_B$ depends on the aspect through only the square of a logarithm.

Here are details about markings in applying the [branch comparison GBR1193–95](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_labels.md). For each fixed modulus impose the given residues along the three axes. On each compatible grid take a simultaneous subsequence of all the finitely many projections needed for that modulus. The real ordered exponents of that projection satisfy the comparison with the **ordinary** $h(a)$ independent of the modulus. One may use the [determinant factorization](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) since the compact geometric threshold is zero. This also applies to sums over transverse characters, by taking the finite translation subgroup in each coordinate, or by the common marking of individual branches. At fixed modulus we start with the largest exponent in that projection. Its excitation energy is at most the given one. An upper estimate on the transported energy gives a fixed finite list of possible target levels. Across moduli tending to infinity through multiples of each fixed integer, a level in that finite list must recur, with the required residues at every fixed modulus. At the target the [integer lift](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube) identifies actual centered indices. This shows that no growth estimate for the momentum as a function of energy was used to transport a label. The reasoning holds also along a sequence of finitely many changes of axes with the same modulus retained throughout.

Use the planar subtraction for the two fixed spectator lengths. Let $\eta(s)$ be the selected top exponent of the projected list. The ordinary top is $h(s)$ and $s h(s)\le P/4$ for $s\ge1/8$. The [individual derivative bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#3-passage-to-individual-slopes) gives
$$
           |\eta'(s)|\le\frac{h(z)-\eta(s)}{s-z}\qquad(0<z<s)         \tag{3}
$$
almost everywhere, with local Lipschitz regularity. One may first use a common countable dense set of $z$ and then continuity.

Set $u=\log(B/s)$ and $X(u)=(-s\eta(s))_+$. For $L\le s\le B$ choose $z=s/L\ge1$. Wherever $X>0$, (3) gives
$$
 \frac{dX}{du}\le-X+\frac{L}{L-1}(s h(s/L)+X)
                      \le\frac{X+P L^2/4}{L-1}.
$$
The upper bound also holds almost everywhere on the zero set. Integrating the shifted quantity $X+P L^2/4$ over an interval of length at most $\log B=L-1$ costs a factor at most $\exp(1)<3$. Hence
$$
                   X(\log(B/L))\le3B e_B+P L^2/2 .
$$
For the last change of length use the direct comparison with left endpoint $1/2$. It gives
$$
  e_1\le h(1/2)-\eta(1)\le(2L-1)[h(1/2)-\eta(L)]
                         \le L P+2 X(\log(B/L)).
$$
This proves (2). The factor $B$ in front of the input excitation is significant.

## 3. Contracting the other spatial lengths

Restore the physical scale $r$. Starting from a level of scaled energy $e_1$ on $(r,r,r)$, shorten one side at a time down to the reference cube. Use $K\ge1+p_4(1/2,1/2,1/2,1/2)$ with the ordinary bulk subtraction. For any pair of spectators $u,v$ between 1 and $r$, the new planar leading exponent at length $1/2$ obeys
$$
      0\le h_{u,v}(1/2)
       =\tfrac12 uv[p_3(u,v,1/2)-p_2(u,v)]
       \le K r^2 .
$$
At a change of one axis from $r$ to 1, an incoming physical excitation cost $E$ gives an outgoing one at most $(2r-1)(E+K r^2)$ by the same marked comparison. The new planar subtraction cancels between the ordinary and marked level at each endpoint. Starting with $E=e_1/r$, three changes give
$$
             E_{\rm ref}\le8r^2 e_1+14K r^5
                  \le 48 r^2 B e_B+16 r^2 P L^2+14K r^5 .           \tag{4}
$$
This argument transports even the longitudinal label. For the two-length application one only needs the one transverse label. Cubic symmetry of the reference cube permits use of the same $M$ for any of the three axes.

## 4. Creating many labeled states from one

On the original finite mesh, conjugate the transfer by the positive vacuum and divide by its Perron value to obtain a reversible Markov operator. Let $f$ be a complex unit eigenfunction in a definite momentum and center character. For every positive integer $j$ set $g_j=|f|\exp(i j\arg f)$, zero at zeros of $f$. This has norm **exactly one**, momentum $j p$ componentwise modulo the periods, and character the $j$th power of the original. Its Dirichlet form is at most $j^2$ times that of $f$. Indeed the squared difference of two complex numbers with radii $a,b$ and phases $z,w$ on the unit circle is $(a-b)^2+ab|z-w|^2$. Replacing the phases by their $j$th powers increases this by a factor at most $j^2$ by the chord inequality. Integrate against the stationary two-point law.

If the proposed moving lower bound fails, pass to a subsequence with a nonzero label and limiting scaled energy at most $200\delta$. For each fixed choice of $r,B,Q$, bounded scaled energy implies bounded centered indices along refinement, by the integer lift at these fixed ratios. Pass to a fixed nonzero integer vector $\mathbf p$. For each fixed $j$, all components of $j\mathbf p$ avoid wrap eventually. The variational principle in this character gives a limiting level at cost at most $200j^2\delta$, since $n(1-e^{-x/n})\to x$ with $n$ ticks per scaled unit. We take the mesh limit first for each fixed choice of parameters and each finite list of $j$. The character is nonconstant whenever $\mathbf p\ne0$.

In particular (4) yields for every such $j$
$$
       M(9600r^2B j^2\delta+16r^2P L^2+14K r^5)\ \ge\ j .           \tag{5}
$$
For the line test one can use a finite version of the conclusion. It is enough that this inequality fail at just one specified $j$.

Now take $j=\lfloor e^{\sigma Q/8}\rfloor$. By [the bound on $B$](WILSON_TWO_LENGTH_FOLD.md#1-sufficient-conditions),
$$
    \log B\le \sigma Q/2+O(\log Q),\qquad
    B j^2\delta\le e^{-\sigma Q/4+O(\log Q)} .
$$
Since $P\le Q^4$ and $r\le C Q^2$, the energy in (5) is bounded by $C'Q^{10}$ with $C'$ independent of $Q$. Thus $\log(2+M(C'Q^{10}))\ge\sigma Q/9$ for every sufficiently large violation. This contradicts (1). The same proof works if test 1 of the two-length argument is stated with any fixed constant times $\delta$.

## 5. A formulation with one translation trace

At the reference spatial cube use the extracted trace at clock 1 in ordinary Perron units with a translation by a fraction $x$ in the selected axis,
$$
      Z(x)=\sum_p b_p e^{2\pi i p x},\qquad
      b_p=\sum_{i:p_i=p}e^{-E_i}\ge0 .
$$
This is an absolutely convergent Fourier series. For example either of the following is sufficient for (1).

* For some $\epsilon,c,C>0$,
  $b_p\le C\exp[-c(\log(2+|p|))^{10+\epsilon}]$ for every $p$.
* $Z$ has derivatives of all orders at the origin and
  $|Z^{(2n)}(0)|\le C\exp(C n^\alpha)$ with $1<\alpha<10/9$.

Indeed $b_p\ge e^{-E_i}$ for any state with that label. For the derivative condition apply the centered finite difference of order $2n$, with the sign chosen to produce the factors $[2\sin(\pi p h)]^{2n}$. Divide by $h^{2n}$ and use Fatou's lemma at zero, obtaining $\sum_p (2\pi p)^{2n}b_p\le |Z^{(2n)}(0)|$. Taking $n$ of order $(\log |p|)^{1/(\alpha-1)}$ with a sufficiently small proportionality constant gives the first bound with exponent $\alpha/(\alpha-1)>10$. Analyticity of $Z$ near zero would be more than sufficient. Compactness alone only gives continuity. Shifted boundary conditions and momentum moments also arise in [Giusti and Meyer's thermal Ward identities](https://arxiv.org/abs/1211.6669). We have not assumed those identities on the extracted lattice tables.

The [Lean checks](scripts/CheckWilsonMomentumReturn.lean) cover the radial estimate, scalar derivative comparison, contraction of three lengths and exponent bookkeeping. They do not prove the spectral extraction, momentum markings or condition (1).
