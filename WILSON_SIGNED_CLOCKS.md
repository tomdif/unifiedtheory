# Recovering the pressure from signed transfer traces

24 December 2026 AST · Conditional result for review · [Earlier line test](WILSON_KLEIN_TUBES.md) · [Invariant test grid](WILSON_INVARIANT_TUBES.md) · [Signed power check](scripts/wilson_signed_clocks.py)

## 1. A weaker long-tube test

Keep the common positive rectangular extraction, compatible meshes, and conventions of [the invariant tube criterion](WILSON_INVARIANT_TUBES.md#1-statement). Take physical width $r$, express lengths in units of $r$, and multiply physical energies by $r$. Write $u,v,y$ for the spatial coordinates, of lengths $1,1,s$, and $x$ for time. Define
$$
 \begin{split}
 P&=1+Y(r/8;r,r,r),\qquad
 B=\left\lceil C_B(1+P/Q)[1+\log(1+P/Q)]\right\rceil,\\
 Q&\ge Q_*,\qquad P\le c_* Q^4/(1+\log Q)^5 .
 \end{split}
$$
Here $Y$ is the ordinary log thermal trace in Perron units with physical arguments. All gap hypotheses below are in the **electric-neutral** sector and are liminf conditions at the specified shapes. Each gap is measured from the ordinary Perron level after removing one copy of that level. Use the following subspaces at $s=B$.

* $\mathcal L^+$ has $p_y=p_v=0$, arbitrary $p_u$, and invariance under all three coordinate site reflections. Along $u$ this includes the even combinations of opposite momenta.
* $\mathcal Z$ has all momenta zero with no restrictions on spatial parities. Write $\mathcal Z^-$ for its subspace with $R_y R_u=-1$. In this last space a gap means the distance of the highest level to the ordinary Perron level.

For some absolute $\sigma>0$ the following tests suffice.
$$
 \boxed{
 G_{\mathcal L^+}(B)\ge Q,\qquad
 G_{\mathcal Z}(B)\ge e^{-\sigma Q},\qquad
 G^{\rm inv}(s)\ge Q \quad(s\in\mathcal S).
 }                                                                  \tag{1}
$$
The simultaneous invariants and the rational grid $\mathcal S$ are as in [§4 of the invariant comparison](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples). There are $O(1+\log Q)$ samples with a pressure crossing available and $O(1+P/Q+\log B)$ without it. Increase the absolute constants $C_B,Q_*$ and decrease $c_*$ as needed.

The conclusion is a uniform positive neutral gap for all sufficiently large spatial cubes on sufficiently fine meshes of the extraction. In particular, for $c>0$ and $t=1600 B[1+(P+Q)e^{\sigma Q}]$ one obtains
$$
              p_3(1,1,1)\le e^{-cQ},\qquad
                U^0(rt;2rt,2rt,2rt)\le e^{-c Q/2},                 \tag{2}
$$
with $p_3$ the scaled bulk-subtracted pressure with three finite periods and $U^0$ the neutral excited trace with physical arguments. In (2) constants can be decreased. The strong gap at the long tube is needed only on $\mathcal L^+$. For instance, a $p=0$ state odd under one spatial reflection can have scaled energy as small as $e^{-\sigma Q}$. The other tested shapes already use only simultaneous invariants.

**Local variant.** For the gap seen in bounded local cylinder correlations, replace $G_{\mathcal Z}$ by $G_{\mathcal Z^-}$ in (1). This allows a state odd under all three spatial reflections to be arbitrarily close to the vacuum. The local variant may be tested with just the two zero-momentum parities $(++-),(--+)$ in the order $u,v,y$ for the weak test, at a fixed constant cost in the threshold as detailed in §8. We get the same pressure estimate and a uniform gap in the neutral space **even under one specified site reflection** with a half-clock ordinary trace bound. See §7 for the thermal conclusion and the hypotheses of its local application.

The new steps are the signed power identity in §2 and a fold with two reflected coordinates in §4. The proof allows destructive interference among the time levels and does not require a lower bound on the overlap of the folded vacuum with the end walls. It does require the actual spectral inputs (1). The existence of the requisite continuum extraction, the inputs and the identification of a nontrivial Yang–Mills theory remain open.

## 2. Two finite algebraic observations

Let $m\ge1$, $d=2m+1$, $N=(m+1)^2$. Suppose
$$
                  p_k=\sum_{i=1}^l \varepsilon_i X_i^k,\qquad
         \#\{i:\varepsilon_i=+1\},\#\{i:\varepsilon_i=-1\}\le m,\quad \varepsilon_i\in\{-1,1\}\qquad(1\le k\le d).
$$
Define $e_j$ by the coefficients through order $d$ of
$$
        \exp\bigg(\sum_{k=1}^d(-1)^{k-1}p_k z^k/k\bigg).
$$
These agree through degree $d$ with the series of $\prod_i(1+X_i z)^{\varepsilon_i}$. Here the bound is per sign, so $l\le 2m$. The numerator and denominator of the latter have degrees at most $m$ and its denominator has constant one. Consequently
$$
     \mathcal R(p)=\det[ e_{m+1+i-j}]_{i,j=0}^m=0 .                  \tag{3}
$$
Indeed the coefficients of the denominator, padded through degree $m$, give a nonzero null vector. This identity permits coincident terms with either sign.

Give $p_k$ weight $k$. The determinant is homogeneous of weight $N$. Its unique term of ordinary degree $N$ is $c_m p_1^N$, where
$$
       c_m=\det[1/(m+1+i-j)!]_{i,j=0}^m
              =\frac{\prod_{i=0}^m i!}{\prod_{i=0}^m(m+1+i)!}>0.
$$
Multiplying the rows by $(m+1+i)!$ gives monic falling factorials of degrees $0,\ldots,m$ at successive integers, hence the Vandermonde formula.

Here is the consequence we use. Let $\mathcal A$ be all nonnegative integer vectors $\alpha$ with $\sum_{k=1}^d k\alpha_k=N$, excluding $(N,0,\ldots,0)$, and $L=|\mathcal A|$. Suppose at the integers $j=0,\ldots,L$ the signed power sums $p_k(j)$ are within $\eta\le1$ of
$$
              q_k(j)=A_k \rho_k^j,\qquad 1\le\rho_k\le\rho_1 .
$$
The signed representation may differ at every $j$. If $|p_k|,|q_k|\le H$ with $H\ge1$, then
$$
      |A_1|^N(\rho_1-1)^L
        \le C_m\, (1+\rho_1^N)^L H^{N-1}\eta .                    \tag{4}
$$
To prove it, (3) gives $|\mathcal R(q(j))|\le C_m H^{N-1}\eta$ by expanding differences of monomials. Apply the polynomial in the forward shift $E$,
$$
                   \prod_{\alpha\in\mathcal A}
                   \left(E-\prod_k\rho_k^{\alpha_k}\right),
$$
at index zero. Every monomial except $p_1^N$ disappears. Each of the surviving factors is at least $\rho_1^N-\rho_1^{N-1}\ge\rho_1-1$, while the sum of absolute coefficients of the shift polynomial is at most $(1+\rho_1^N)^L$. Divide by the fixed $c_m$ to obtain (4). If all $|q_k(j)|\le H$ but $\rho_1$ might be large, applying the same proof to $q_k(j)/\rho_1^{kj}$ gives the stronger bound
$$
      |A_1|^N(1-1/\rho_1)^L
          \le C_m\, 2^L H^{N-1}\eta .                             \tag{5}
$$
In fact divide $p_k(j)$ by the same factor. These remain signed power sums at every $j$. Now the leading ratio is one and all others are at most $1/\rho_1$.

One can reduce $L$ by replacing $\mathcal R(p)$ by $[\mathcal R(p)+(-1)^N\mathcal R(-p)]/2$, which also vanishes and has the same leading coefficient. This removes all the monomials of ordinary degree incongruent to $N$ modulo two. We keep the full count.

A separate shift polynomial protects the vacuum from cancellation. Let $0\le r_i\le1-\theta$ with $0<\theta\le1$, at most $m-1$ in number, and arbitrary real weights $b_i$. Then
$$
 \max_{1\le j\le m}\left|1+\sum_i b_i r_i^j\right|
                            \ge(\theta/2)^{m-1}.                   \tag{6}
$$
Apply $\prod_i(E-r_i)$ at index one. Its action on the constant is $\prod_i(1-r_i)$, and the absolute coefficient sum is $\prod_i(1+r_i)$. No separation between the other ratios is needed.

A version needing separation only for the negative signs will be useful. If there are at most $m$ negative ratios $r_i\in[0,1-\theta]$, and any finite number of positive terms with ratios $b_l\ge0$, then
$$
  \max_{1\le j\le 2m+1}\left|1+\sum_l b_l^j-\sum_i r_i^j\right|
                        \ge(\theta/2)^{2m}.                       \tag{6a}
$$
Apply $\prod_i(E-r_i)^2$ at index one. Every positive term contributes $b_l\prod_i(b_l-r_i)^2\ge0$, including when $b_l=1$. Each negative term disappears. The constant contributes $\prod_i(1-r_i)^2$ and the coefficient norm is at most $2^{2m}$.

## 3. Low levels on one line

Write $\mathcal L$ for the neutral momentum line without parities. We may use either short axis by exchange. On a mesh let $\Delta$ be the gap of $I-P_{\rm M}$ in $\mathcal L^+$ for the ordinary Perron-transformed Markov operator, and use its stationary law and Dirichlet form. Consider a unit eigenfunction $f$ of energy $d_f$ for $I-P_{\rm M}$ on the line with nonzero $p_u$. It can also be chosen with definite $R_v,R_y$ parities. The function
$$
                  b=(|f|+R_u|f|)/2
$$
is in $\mathcal L^+$, has mean at most one, and has energy at most $d_f$ by contraction. Thus $\|b-\mathbb E b\|_2\le\sqrt{d_f/\Delta}$. Clip $f$ radially at radius two to obtain $w$. Since $|f|\le2b$,
$$
              \|w-f\|_2\le2\sqrt{d_f/\Delta},\qquad
                    \mathcal E(w^2)\le16d_f .
$$
Here the disk projection contracts distances and squaring on the disk has Lipschitz constant four. Also $\|w^2\|_2\ge\|w\|_2^2$. The two functions $w^2,R_u w^2$ have distinct nonzero momenta when $4p_u\ne0$ in angular tick units. They are orthogonal also for the form. Their sum is in $\mathcal L^+$ off constants. This contradicts $d_f<\Delta/100$, since $16/100<(1-2/10)^4$. For bounded scaled energies, $4p_u=0$ with $p_u\ne0$ is excluded eventually by [GBR1250](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) at the clock equal to that spatial length. All spectator ratios are fixed before refining the mesh and each such state has thermal probability bounded below.

At zero momentum decompose into the eight real parity spaces. The modulus of a real eigenfunction in any of them is in $\mathcal L^+$. There is at most one level per parity below $\Delta/100$. Otherwise every real unit combination of an orthonormal pair has energy at most $\Delta/100$ and hence mean absolute value at least $\sqrt{99/100}$. Its angular average over the pair is at most $2\sqrt 2/\pi$, by averaging a real sinusoid and using Cauchy–Schwarz. This is impossible. These arguments pass to logarithmic energies because $n(1-e^{-E/n})\to E$ for bounded $E$ and $n$ ticks per scaled unit.

At $B$ consider the line along $v$ and split by the sign of $R_yR_u$. Each sign includes four of the parity spaces at zero momentum. Hence the **fifth** level of either sign, including the Perron level in the positive count, has excitation energy at least $Q/200$ in the limit. By (1) every nonvacuum level on the line has excitation energy at least $\delta=e^{-\sigma Q}$. In the local variant every negative level still has this bound. Exchange of $u,v$ shows that on either line the only possible excitation below $\delta$ has zero momentum and all three parities odd. Indeed if $R_yR_u$ and $R_yR_v$ both equal $+1$ then all parities agree, and the even case is covered by the strong test. For the pressure calculation we will only use $0<\sigma\le1$.

## 4. Two reflections and the two readings

Let $K(a,s)$ be the neutral partition at clock $a$ closed by $R_y R_u$. Use the ordinary bulk and planar subtractions of [the one-reflection proof](WILSON_KLEIN_TUBES.md#3-a-reflected-trace-determines-the-long-period-pressure), so
$$
        h(s)=s[p_3(1,1,s)-p_2(1,1)],\qquad
        D(s,v)=F(1,1,s,v)-sv\,p_2(1,1).
$$
Write the statements below first at integral compatible lengths and take a common refinement of the extraction at all finitely many shapes used. We may do this on any subsequence. The time trace sees only $p_y,p_u$ each equal to zero or $\pi$, since $R_y R_u$ negates them. The $\pi$ labels leave every bounded scaled energy range as in §3. The remaining time levels are on the line along $v$ and their coefficients are signs after diagonalizing the involution.

Fold the $y$ circle at the two fixed planes. The other reading has the form
$$
             K(a,s)=\sum_i c_i(a)e^{(s/2)\eta_i(2a)},\qquad c_i(a)\ge0,
                                                                    \tag{7}
$$
where $\eta_i$ are the ordinary exponents at spatial lengths $(1,1,2a)$ **in $\mathcal L^+$**, and the coefficients do not depend on $s$. The doubled coordinate $x$ now plays the role of the long axis and the line is along $u$. We need the parity and momentum restrictions simultaneously.

Here are details of the endpoint law in (7), using the [ordinary folded construction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/klein.md#3-reading-the-reflected-length) and the [sign argument for K81](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/triple.md#1-positive-enlargements-and-the-triple-fold). In the second strip use the reflected $u$ coordinate. The doubled tangential wall has the free involution $J:(x,u,v)\mapsto(x+a,-u,v)$. For each of the two transverse bits, the seam signs at one join and their $J$ images at the other form a closed tangential sign field with trivial two-plane fluxes. Each chosen flux occurs twice. Multiply links on each wall by a sign cochain $h_0$ with this curl. This removes the two stacks. Existence also follows by moving the seam to its reflected representative by a vertex sign and using the transverse seam on the second strip.

At each endpoint, the new constraint is $V(Je)=\eta(e)V(e)$ on oriented links, with inverse on reversed links, one independent Haar variable per pair, and $\eta=h_0 J^*h_0$ a flat, $J$-invariant sign cochain. Denote this measure by $B_\eta$. The $y$ electric bit inserts the doubled $x$ seam flip $\Omega_x$ at an end by moving that bit to the first normal bond. Averaging amounts to using $(1+\Omega_x)B_\eta/2$ at both ends, as the projection commutes with the ordinary transfer. Pairing the identical endpoint measures gives the nonnegative coefficients. One transfer on each end regularizes the measures. The total volume and planar area are unchanged by folding.

We verify the symmetries on gauge-invariant states. A replacement of $\eta$ by $\eta\,\partial w$ with a vertex sign $w$ invariant under $J$ leaves the endpoint functional unchanged. Indeed choose a vertex gauge $g$ with $g(Jp)g(p)=w(p)$ on each free pair. This changes precisely that constraint and preserves independent Haar measure. The $v$ seam flip acts on paired links together. The $u$ seam flip at zero changes $\eta$ by the coboundary of the sign negative at $u=0$ and positive elsewhere, which is $J$-invariant. Thus after $\Omega_x$ projection all three neutralities hold.

For any coordinate site reflection or a translation in $x,v$, denote the action by $S$. It commutes with $J$. The ratio $S^*\eta/\eta$ is flat with trivial holonomies and equals $\partial w$. The product $w(Jp)w(p)$ is constant. Test it on the path along $x$ from $(0,0,0)$ to $(a,0,0)$. The full $x$ holonomy is positive because $\eta=h_0J^*h_0$. The reflections in $u,v$ fix the path, and the $x$ reflection completes a full $x$ circle. Translation in $x$ preserves the half-circle product since $\eta$ on this line is $a$-periodic. For a translation in $v$ the two paths differ by a rectangle whose short sides are $J$ partners, so flatness gives the same product. Hence $w(Jp)w(p)=1$ in each case. The projected flip $\Omega_x$ commutes on physical states with these actions up to a change of seam by gauge. This proves all the claimed invariances and (7).


## 5. A finite set of lengths determines the tail

Take $m=4,d=9,N=25$ and $L=1290$ as in §2. Use
$$
       a_0=B/(2d^2),\qquad a_j=j a_0\ (1\le j\le d),
       \qquad s_i=B/2+iB/(2L)\ (0\le i\le L).
$$
These auxiliary rational lengths require no extra gap hypotheses. The large fixed $L$ will only affect absolute constants. We detail the estimates because an exponentially small signed trace cannot be divided out without control.

For any sufficiently small fixed $\xi>0$, increase $C_B$ to ensure
$$
    D(s,v)\le\xi QB\quad(a_0/4\le s,v\le B),
              \qquad B h(a_0/4)\le\xi QB.                          \tag{8}
$$
This follows from $s h(s)\le P/4$, monotonicity of $D(s,v)/(sv)$ and the [square comparison](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle) at $a_0/4\ge1$. In fact $P(1+\log B)/(QB)$ can be made arbitrarily small uniformly.

Use the projected determinant comparison of [the invariant proof](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator) for each sign on the line along $v$, and separately the even line along $u$. The spatial group needed here is smaller. Use the longitudinal translations through fractions of the long period of a fixed common denominator and the full translations on the untouched short axis, with or without the reflections. For that denominator the group-average holomorphy argument is unchanged. For the sign split take first the projector onto the enlarged line, then onto the same space invariant also under $R_yR_u$. Their difference is the negative projector. Both sign determinants divide the ordinary determinant by the same real multiplicity and holomorphic factorization argument. A projected list need not contain the top level for the distance comparison, which uses the ordinary upper bound on every reciprocal zero. Choose the denominator so large that all states on the enlarged space at $B$ of scaled energy below $2Q$ have actual longitudinal momentum zero, by [A182](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/transport.md#2-a-true-integer-lift-on-the-cube). This applies to joint translation components before projecting by reflections. At the smaller lengths, the actual projected spaces are contained in the enlarged ones. For the $k$-th ordered distance $G_k$ below the top in the enlarged space, [GBR1186](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md#3-passage-to-individual-slopes) gives
$$
     G_k(s)\ge z\,G_k(B)-(1-z)h(a_0/4),\qquad
            z=(s-a_0/4)/(B-a_0/4),\qquad 2a_0\le s\le B .
$$
An infinite distance can be truncated at a finite lower bound. Equivalently use constant rank if fewer than $k$ levels survive. Apply this to $k=5$ for each sign and $k=2$ for the even line. By §3, (1) and (8), the resulting lower bounds exceed $q=10^{-6} Q$ with slack, uniformly on the finite set of lengths needed. The same reasoning works on any further subsequence.

At each $s_i$ retain at most the first four levels of each sign on the line in the first reading of §4. At a degenerate cutoff of the list take a basis of eigenvectors of the involution. Under refinement a diagonal subsequence gives exponents $\eta_\ell(s_i)$, possibly minus infinity, and signs $\varepsilon_\ell(s_i)$. Terms at minus infinity contribute zero. At every $1\le k\le d$ and $a=a_j$ define
$$
           p_k(i)=\sum_{\ell}\varepsilon_\ell(s_i)
                                    e^{ka\eta_\ell(s_i)} .
$$
The same retained levels and signs serve for all clocks at fixed $s_i$. In the folded reading at spatial length $2ka\le B$ keep just the Perron level. Let $A(ka)$ be its nonnegative coefficient. It has a finite subsequential limit by (7) at $s=B/4$ and the ordinary upper bound in the time reading.

For an absolute $\kappa>0$, for instance $10^{-10}$ after taking $\xi$ small, these give
$$
 \left|p_k(i)-A(ka)\exp[(s_i/2)h(2ka)]\right|
                               \le e^{-\kappa QB}.                 \tag{9}
$$
Indeed at time $ka$ use the ordinary earlier clock $a_0/2$ for absolute values of omitted levels. The error is at most
$\exp\{D(s_i,a_0/2)-(ka-a_0/2)(q-h(s_i))\}$.
The half-period momenta are included in this tail on sufficiently fine meshes. For the folded error use the positive sum at $s=B/4$ bounded by the ordinary partition at $(B/4,ka)$. The error is at most
$\exp\{D(B/4,ka)-(s_i/2-B/8)(q-h(2ka))\}$.
Both estimates have slack for limits and their sum gives (9). In particular $|p_k(i)|$ and the approximants in (9) are bounded by $2e^{\xi QB}$.

At $s_L=B$ the retained vacuum has sign $+1$ and every negative term has excitation energy at least $\delta=e^{-\sigma Q}$ by §3. Divide the $j$-th clock sum by $e^{j a_0 h(B)}$. Apply (6a) to the excited ratios at clock $a_0$. Since $a_0\ge1$ we can take $\theta=\delta/2$. Thus for at least one $a=a_j$,
$$
                  |p_1(L)|\ge(\delta/4)^{2m}.
$$
Here $p_1$ is for that chosen clock. By (9), $A(a)e^{(B/2)h(2a)}$ has at least half this size, increasing $C_B,Q_*$ if necessary. The $k$-th approximants in (9) are geometric in $i$ with
$$
          A_k=A(ka)e^{(B/4)h(2ka)},\qquad
          \rho_k=e^{B h(2ka)/(4L)} .
$$
By monotonicity and nonnegativity of $h$ we have $1\le\rho_k\le\rho_1$. Furthermore
$$
               |A_1|\ge \tfrac12(\delta/4)^{2m} e^{-\xi QB}.
$$
Apply (5) with this $a$ and $H=2 e^{\xi QB}$. Its right side after division by $|A_1|^N$ is at most
$$
      C'_m \exp\{ -\kappa QB+(2N-1)\xi QB +2Nm\sigma Q\}.
$$
Take $\xi$ small compared with $\kappa/N$, and $C_B$ sufficiently large in terms of $m,N,\kappa$, using $\sigma\le1$. This gives $1-1/\rho_1\le e^{-c_0 QB}$ for an absolute $c_0>0$. Since $2a\le B$ we obtain, with a possibly smaller $c_0$,
$$
              \boxed{\qquad B h(s)\le e^{-c_0 QB}\quad(s\ge B).\qquad}       \tag{10}
$$
This argument uses the signed traces only at real lengths. It does not continue through crossings of their individual eigenvalues.

## 6. Returning to a cube and admitting the small gap

Equation (10) is the long-interval input to [the invariant grid and root potential argument](WILSON_INVARIANT_TUBES.md#4-choosing-the-samples). Namely choose $g=\beta Q$ with fixed $0<\beta\le\min(1/4,c_0)$, use $M=1+16P/g^2$, and apply the grid comparison from the possible crossing of $\epsilon g$ until $11B$. If $h(1/4)>\epsilon g$, the [root potential bound](WILSON_ROOT_POTENTIAL.md) at the crossing with $A=g/8,T=gB$ forces
$$
               g/8\le C\sqrt M(1+\log M)^{5/2},
$$
contradicting the pressure hypothesis after decreasing $c_*$ and increasing $Q_*$. The [vacuum tail](WILSON_VACUUM_TAIL.md) from $1/4$ and the [ordinary two pressure comparisons](WILSON_SQUARE_GAP.md#3-from-large-aspect-to-a-fixed-aspect) give
$$
               h(1/2)+p_3(1,1,1)\le e^{-cQ}
$$
for some absolute $c>0$ independent of $0<\sigma\le1$. Fix $\sigma\le\min(1,c/16)$.

For (1) in its original form, transport the **whole line** gap from $B$ to $1$ with left endpoint $1/2$, by the same ordered comparison. It gives
$$
       G_{\mathcal L}(1)\ge\delta/(2B-1)-h(1/2)\ge\delta/(4B).
$$
On the cube all three lines have the same bound. By [the clipped product argument](WILSON_KLEIN_TUBES.md#2-from-one-momentum-line-to-the-plane-at-the-pivot) this implies $G^0(1)\ge\delta/(400B)$. Indeed for a low neutral character the modulus has all momenta zero. The product of the unit-disk clipping and its conjugate reflected in axis $i$ lies on line $i$ at $2p_i$. The one-step energy is at most four times the original and the norm is at least $1-2\sqrt{2/100}$ if the one-step ratio to the line gap is below $1/100$. Excluding the half-period frequencies forces all three momenta to be zero, a contradiction.

Take $t=1600 B[1+(P+Q)/\delta]$. At the unit spatial cube the neutral excited trace at this clock is at most
$$
             \exp\{P-(t-1/8)\delta/(400B)\}.
$$
This expression is at most $e^{-3Q}$. The enlargement of spatial periods to $2t$ costs at most $8t^4p_3(1,1,1)$ in the neutral log by [the neutral enlargement proof](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables). Since $P,B$ are at most polynomial in $Q$, the enlarged clock is bounded by a polynomial times $e^{\sigma Q}$. Our choice of $\sigma$ gives (2) after reducing $c$ in its conclusion. The limiting trace bound at this one geometry transfers to fine meshes at the nearest clock and spatial periods twice that clock. [N10](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/rigidity.md) gives the asserted neutral gap on all sufficiently large cubes.

## 7. Local variant without a bound on the all-odd level

Let the weak test cover $\mathcal Z^-$ only. Equations (9) and (10) and the argument through $h(1/2)+p_3(1,1,1)\le e^{-cQ}$ still hold. Transport from $B$ to $1$ on the line along $v$ **except its zero-momentum all-odd part**. Use the enlarged line of §5 and subtract its all-odd component with the additional average over every translation along $v$. The two translation averages commute with the reflection projectors. This is an orthogonal projector and its traces use the same holomorphic readings by expanding the product $\prod_{i=u,v,y}(1-R_i)/2$. At $B$ its gap is at least $\delta$, by §3 and the choice of the longitudinal denominator. At $1$ the exact line with just the zero-momentum all-odd part removed is contained in it. Thus on all three lines of the cube the energy outside the vacuum and this possible exceptional space is at least
$$
                               \lambda=\delta/(4B).
$$


Here are details excluding mixed momenta in the presence of the exceptional space. At finite mesh let $\Delta$ denote the corresponding one-step line gap on the cube. Let $f$ be a neutral unit eigenfunction of definite momentum with $p_u\ne0$ and one-step energy $d_f<\Delta/100$. Now $b=(|f|+R_u|f|)/2$ has momentum zero and is even under $R_u$. Hence the same clipping as in §3 gives $\|w\|_2\ge1-2\sqrt{d_f/\Delta}$ at radius two. With $J=R_vR_y$ the function $(|w|-J|w|)/2$ has momentum zero and is $J$-odd. It has norm squared at most $d_f/\Delta$ since its projection costs no energy and the exceptional space is $J$-even. Consequently $z=w(Jw)$ satisfies
$$
       \|z\|_2\ge \langle |w|,J|w|\rangle
                \ge(1-2\sqrt{d_f/\Delta})^2-2d_f/\Delta,\qquad
       \mathcal E(z)\le16d_f .
$$
The energy estimate follows by the triangle inequality for one-step differences and the bound two on both factors. But $z$ has momentum $(2p_u,0,0)$ which is nonzero for any putative bounded-energy violation on fine enough meshes. This contradicts $16/100<[(1-2/10)^2-2/100]^2$. The choice of nonzero coordinate is arbitrary. A zero-momentum state even under $R_y$ already has the line bound. Decomposing the full neutral spectral space into momenta before projecting by $R_y$ proves
$$
                           G^{0,+y}(1)\ge\delta/(400B).
$$

Use the same clock $t$ and trace estimate as in §6 with the neutral, $R_y$-even projection. Separate log convexity in the spatial lengths is available by [K22](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/two.md#4-neutral-reflection-projections-in-every-length), and the projected partition lies between the ordinary vacuum term and the ordinary partition at every shape. The upper bound on the cost of enlargement is unchanged. Thus $U^{0,+y}(rt;2rt,2rt,2rt)\le e^{-cQ/2}$. By [K33–34](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/rigidity.md) this gives a positive lower bound in physical units on the reflected neutral gap on sufficiently large even cubes of sufficiently fine meshes, and the ordinary half-clock trace there is at most 40. The bounded local cylinder consequence on periodic four-cubes is [K39–40](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/local.md), under its support and physical-unit conventions. The limit for unbounded renormalized fields needs its own estimates.

All constants in this reduction are existential. In particular the large auxiliary grid in (4)–(5) is used in the proof. The hypotheses require no numerical data on these reflected traces. Neither the continuation in physical volume nor the finite identities establish (1) for a refining Wilson trajectory.


## 8. Only two parities need a weak lower bound for local correlations

Write the three parity signs in order $u,v,y$. In §7 it is enough to assume that the zero-momentum neutral levels in $(++-)$ and $(--+)$ have scaled energies at least $100\delta$ at $B$. Equivalently, use $e^{-\sigma Q/2}$ there and increase $Q_*$. To obtain the full conclusion of §6 also test $(---)$ with lower bound $\delta$.

To verify this, take a zero-momentum neutral unit eigenfunction $f$ with unequal short parities, at one-step energy $d_f$. Its modulus is in $\mathcal L^+$. If $d_f<\Delta/100$, the unit-disk clip $w$ satisfies $\||w|-1\|_2\le\sqrt{2d_f/\Delta}$. With $S$ exchanging $u,v$, the product $z=w(Sw)$ is in $(--+)$ at momentum zero. It has energy at most $4d_f$ and norm at least $1-2\sqrt{2d_f/\Delta}$. Thus the $(--+)$ gap in one-step units is at most $4d_f/(1-2\sqrt{2/100})^2<10d_f$. Passing to scaled energies rules out a level below $\delta$ with unequal short parities. Of the remaining signs only $(++-),(--+)$ belong to $\mathcal Z^-$. The strong test handles $(+++)$.

## 9. Finite checks

The [exact script](scripts/wilson_signed_clocks.py) checks the rational determinant coefficients $c_m$ and partition counts for $1\le m\le8$. In addition to the tests with at most $m$ terms in total, it checks all 70 assignments of four signs of each kind on eight terms with distinct and with repeated roots. The doubled filter is checked also with a positive term at the vacuum. See the [output](data/wilson_signed_clocks.json). The [Lean lemmas](UnifiedTheory/Audit/WilsonSignedClocks.lean) treat the action of finite shift polynomials on sums, norm and survivor bounds, the doubled factors and numerical margins. They do not formalize the determinant identity, the transfer geometry or the existence of the spectral inputs.

~~~sh
python3 -B scripts/wilson_signed_clocks.py
lake env lean UnifiedTheory/Audit/WilsonSignedClocks.lean
lake env lean scripts/CheckWilsonSignedClocks.lean
~~~

