# A transverse displacement test for the Wilson wall correlations

[Observation on spatial walls](WILSON_WALL_STRIP.md) · [Transfer direction](WILSON_TRANSFER_AUDIT.md) · [Companion product comparison C1504](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_force_tight.md#2-product-counting-before-the-mesh-limit) · [Companion zero-momentum trace A232–242](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/rank_pressure.md)

The full gap on a periodic spatial cube can be tested using at most $2n$ of the $n^3$ fine translation characters, at a factor of four in the gap of the Markov operator. A single random displacement of one wall record makes this projection without estimating individual momentum channels. Moreover **only events of probability between $1/4$ and $3/4$ need the transverse test**. For rarer events one can randomize all three coordinates instead. This is a reduction of the required Wilson estimate. No uniform lower bound on the resulting binary disagreements is proved.

## 1. The observation and the shifts

Use the isotropic $SU(2)$ Wilson transfer in stationary infinite time at finite cutoff on a spatial cube of side $n$, in ticks. Denote its physical Perron-normalized Markov operator on cut observables by $P$, with stationary law $\pi$, and its top centered eigenvalue by $q$. It is compact, self-adjoint and positive semidefinite. Spatial translations $G=(\mathbb Z/n)^3$ and the signed coordinate permutations preserve $\pi$ and commute with $P$. This uses the full physical space without selecting an electric sector. In particular taking pointwise products of invariant functions preserves gauge invariance.

Use the wall orbit record of [the strip comparison, §1](WILSON_WALL_STRIP.md#1-the-statement), or more generally a record on $[0,h]$ with the conditional expectation $Uf=\mathbb E[f(X_0)\mid R]$ satisfying
$$
                 P^h\le U^*U+\epsilon I.                         \tag{1}
$$
For walls that comparison takes $b\asymp\log n$, $L=\lfloor b^{1/100}\rfloor$, $h\sim6L^2\log n$, and $\epsilon\le n^{-3+o(1)}$. Only (1) and the stationary Markov property with time reversal are used below.

Read the same record backwards on $[-h,0]$ and forwards on $[s,s+h]$, $s\ge1$. Before the second reading translate the entire spatial field by a uniform element of a subgroup $S\subset G$, independently of the field. Return the record in its original coordinates, **without the translation label**. Equivalently translate the second mask and pull its data back to the fixed mask. The mask need not be periodic under the shifts. Denote the two outputs by $R_-,R_+^S$. For even $n$ use the subgroup
$$
             H=\{(0,u,v)\in G:u+v\equiv0\pmod 2\}.
$$
For odd $n$ take the whole transverse group $\{(0,u,v)\}$. When $4\mid n$ one can optionally enlarge $H$ by the generator $(n/2,0,0)$. Write $\rho_S$ for maximal centered correlation of the two outputs. For an event $A$ in the common record space put
$$
 p_A=\Pr(R_-\in A),\qquad
 d_S(A)=\Pr\big[\mathbf1_A(R_-)\ne\mathbf1_A(R_+^S)\big].
$$

Our finite inequalities are
$$
\begin{split}
     2q^{2(s+h)}-1&\le \rho_H+\epsilon,\\
     1-q^{s+h}&\ge(1-\rho_H-\epsilon)/4.                           \tag{2}
\end{split}
$$
There is also a sufficient test with events only. Let $0<v\le1$ satisfy both rows
$$
\begin{array}{lll}
        d_G(A)\ge2v p_A &\text{whenever}&0<p_A<1/4,\\
        d_H(A)\ge v     &\text{whenever}&1/4\le p_A\le3/4 .
\end{array}                                                       \tag{3}
$$
Then
$$
             \boxed{\displaystyle
              1-q^{s+h}\ \ge\ \tfrac14\big(v^2/128^2-\epsilon\big).}      \tag{4}
$$
In particular at $D$ ticks per physical unit with $s/D\to t>0$, $h/D\to0$, $\epsilon\to0$, a common $v>0$ on all sufficiently large physical cubes would give a lower bound $-t^{-1}\log(1-v^2/65536)$ on the lower limit of the finite-volume physical gaps. Conversely a uniform bound $q^s\le\theta<1$ implies (3) with $v=3(1-\theta)/8$, since $d_S(A)\ge 2(1-q^s)p_A(1-p_A)$. The target still involves arbitrary events of the joint wall law in each indicated probability range. Passing to reconstructed fields requires the corresponding limit and identification assumptions.

## 2. A comparison on the cut

Let $\Pi_S$ be the orthogonal average over $S$ and $q_S$ the top of $P$ on centered $S$-invariant functions, set to zero for an empty space. We claim that for every integer $j\ge1$,
$$
                      q_H^j\ge 2q^{2j}-1.                          \tag{5}
$$
Take $q>0$ and choose a joint unit eigenfunction $f$ of $P$ and the translations with eigenvalue $q$ and momentum $p\in G$, using the characters $e^{2\pi i p\cdot x/n}$. If $2p=0$, each coordinate of $p$ is $0$ or $n/2$ in the even case, and only $0$ is possible for odd $n$. By permuting the coordinates two equal entries can be put in the last two positions. Then $f$ itself is $H$-invariant after that permutation, also with the optional longitudinal generator when $4\mid n$. In this case $q_H=q$.

Otherwise permute to have $2p_1\ne0$. Let $\sigma$ reverse the last two spatial axes, so $f\circ\sigma$ has momentum $(p_1,-p_2,-p_3)$. Consider the two-component complex vector
$$
       u=2^{-1/2}\big(f,\overline{f\circ\sigma}\big),\qquad
       J(z,w)=\frac{(|z|^2-|w|^2,\,2z\bar w)}
                         {\sqrt{|z|^2+|w|^2}}\in\mathbb R\oplus\mathbb C,
       \qquad J(0,0)=0 .
$$
This is the Hopf map extended homogeneously. Its length is the input length. The first coordinate of $J(u)$ is translation invariant and odd under $\sigma$, hence centered. The complex coordinate has momentum $(2p_1,0,0)$, hence is centered and $H$-invariant. The optional longitudinal generator acts trivially as well. Thus $J(u)$ has summed squared $L^2$ norm one and both coordinates are in the tested space. No fourth moment of $f$ is needed.

For two vectors $u,u'$ of lengths $r,r'$ the real inner product satisfies
$$
    J(u)\cdot J(u')=
            2\frac{|\langle u,u'\rangle|^2}{rr'}-rr',
$$
where the fraction at a vanishing denominator is zero. Apply this at $X_0,X_j$. We have $\mathbb E\langle u,u'\rangle=q^j$, since the reflected conjugate has the same transfer eigenvalue. Also $a=\mathbb E rr'\le1$. By weighted Cauchy–Schwarz,
$$
         q_H^j\ge \mathbb E[J(u)\cdot J(u')]
                     \ge 2q^{2j}/a-a\ge2q^{2j}-1 .
$$
Here $a>0$ since $q>0$. For $q=0$ (5) is automatic. In particular $1-q_H^j\le4(1-q^j)$.

The surviving labels are $(k,0,0)$ and, when $n$ is even, $(k,n/2,n/2)$. The optional generator restricts $k$ to even residues. This is a finite first-gap comparison, independent of pressure or shape limits. The [earlier product argument C1504](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/crossover/orbit_force_tight.md#2-product-counting-before-the-mesh-limit) transports character counts assuming an invariant energy bound. [A232–242](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/rank_pressure.md) concerns the exponential rate of a fully zero-momentum trace on long rectangles. Neither a trace approximation nor a claim about the gap on fully zero momentum alone enters (5).

## 3. Markov kernels for the displaced records

The record pair has reversible Markov operator
$$
                  K_S=U P^s\Pi_S U^* .
$$
Indeed condition on the inner cuts at $0,s$, use the independent outside paths and time reversal, and average the translation of the second inner cut. In particular $0\le K_G\le K_H$ in quadratic form since the projections commute with $P$ and $\Pi_G\le\Pi_H$. Thus $d_G(A)\ge d_H(A)$ for every event. The centered norm $\rho_S$ satisfies
$$
                    q_S^{s+h}-\epsilon\le\rho_S\le q_S^s.          \tag{6}
$$
The upper bound is contraction. For the lower bound write $K_S=BB^*$ with $B=UP^{s/2}\Pi_S$ and apply (1) to $B^*B$ on the centered subspace. Inserting (5) with $j=s+h$ proves (2).

To prove (4), first deduce $1-\rho_G\ge v^2/2$. For every $p_A\le1/2$ the probability of crossing from $A$ to its complement is $d_G(A)/2\ge v p_A$ by (3). For a nonnegative function $g$ supported on a set of probability at most $1/2$, integrate the disagreements of the events $g^2>r$ over $r>0$. With primed values at the other end of the $G$ pair,
$$
       2v\|g\|_2^2\le\mathbb E|g^2-(g')^2|
       \le 2\|g\|_2\sqrt{2\langle g,(I-K_G)g\rangle}.
$$
Subtract a median from an arbitrary real function and use this bound on its positive and negative parts. Their two Dirichlet forms sum to at most the original one, while their squared norms sum to at least the variance. This proves the claim. Equation (6) now gives
$$
                      1-q_G^{s+h}\ge v^2/2-\epsilon .               \tag{7}
$$

## 4. A balanced binary reading for a nontrivial character

Put $j=s+h$, $\delta=1-q_H^j$. Suppose for contradiction that $\delta+\epsilon\le v^2/128^2$. Choose a joint unit centered eigenfunction $f$ for $q_H$ with translation character trivial on $H$. By (7) the character is nontrivial on $G$. The modulus is $G$-invariant. With $\mu=\mathbb E|f|$, the elementary modulus contraction for a stationary $j$-step pair gives
$$
       (1-q_G^j)(1-\mu^2)
             \le\langle |f|,(I-P^j)|f|\rangle\le\delta .
$$
Thus $1-\mu^2\le 3/128^2$. Put $Z=f/|f|$ when nonzero and $Z=1$ at zero. The atom $\pi(f=0)$ is at most $1-\mu^2$ by Cauchy–Schwarz. Also $\|Z-f\|_2^2=2(1-\mu)\le6/128^2$.

Set $F=Uf$. For the left record and the cut $X_0$,
$$
           \|F(R_-)-f(X_0)\|_2^2=1-\|Uf\|_2^2\le\delta+\epsilon
$$
by (1). The same holds for the right record with the shifted cut at $s$. Since $f$ is $H$-invariant, the latter cut value is simply $f(X_s)$. Hence
$$
 \begin{split}
 \|F(R_-)-Z(X_0)\|_2&\le(1+\sqrt6)/128,\\
 \|F(R_-)-F(R_+^H)\|_2&\le(2+\sqrt2)v/128 .                      \tag{8}
 \end{split}
$$
The second line uses $\|f(X_0)-f(X_s)\|_2^2=2(1-q_H^s)\le2\delta$.

Take a uniform direction $\theta$ on the circle and a uniform real threshold $a\in[-1/20,1/20]$ independently. Use the same event $A=\{\Re(e^{-i\theta}F)>a\}$ at the two ends. Compare it on the left with $\{\Re(e^{-i\theta}Z)>0\}$. Away from $f=0$ the phase law is invariant under the subgroup of roots of unity given by the character. Its order is at least two, so for almost every $\theta$ a semicircle has conditional probability in $[1/3,2/3]$. Indeed the orbit count is half the order rounded up or down, and endpoints have zero mass for almost every direction. Including the zero atom changes the probability by at most $3/128^2$. Thus if $p_A$ is outside $[1/4,3/4]$, the left comparison disagrees with probability greater than $1/13$.

For fixed data this comparison can disagree only if $|\Re(e^{-i\theta}Z)|\le |F-Z|+|a|$. A uniform angle satisfies $\Pr(|\cos\theta|\le x)\le x$ for $x\ge0$, by the chord bound on $\arcsin$. Averaging (8) shows that the probability over the parameters of an unbalanced event is at most
$$
                   13\big((1+\sqrt6)/128+1/40\big).
$$
On the other hand a uniform threshold between the two projected values costs at most ten times their distance, so $\mathbb E_{\theta,a}d_H(A)\le10(2+\sqrt2)v/128$. Since
$$
         13\big((1+\sqrt6)/128+1/40\big)+10(2+\sqrt2)/128<1,
$$
some fixed parameter choice gives a balanced event with disagreement below $v$, contradicting (3). This proves $\delta+\epsilon>v^2/128^2$ and hence (4) by (5).

### Additional randomization for rare events

In the Wilson case, in the **first row only** of (3) one can replace $G$ by all translations together with independent uniform electric center flips. A flip in one spatial direction multiplies the spatial links crossing a fixed seam in that direction by $-1$ at every time. Each plaquette picks up an even number of signs. This symmetry commutes with the transfer and preserves the unique stationary Perron law. Moving the seam is a gauge transformation with center values on the intervening slice, so the flips commute with translations on gauge orbits. Apply the random symmetry to the second strip before reading it, keeping the choice private.

Indeed (7) applies to the enlarged abelian group since its invariant space is still contained in the $H$ invariants. Choose $f$ jointly diagonal also for the flips, which is possible on the top $H$ eigenspace. Its character on the enlarged group is nontrivial, its modulus is invariant, and the root-of-unity argument in §4 is unchanged. Thus only the rare-event row can be restricted in this way without changing the proof. The extra randomization makes its disagreement weakly larger.

## 5. What a displacement average can miss

There is a simple obstruction to replacing both tests by uniform translation over all three axes using just the symmetries of §2. Take a reversible walk on $G$ with a uniform stationary point, each step holding with probability $1/2$ and otherwise moving by a uniformly chosen signed coordinate step. It commutes with translations and all signed coordinate permutations and has nonnegative spectrum. Its top centered eigenvalue is $1-(1-\cos(2\pi/n))/6$. Observing the point itself satisfies (1) with $\epsilon=0$. A uniform displacement over $G$ erases all dependence even at zero separation. The $H$ displacement still sees a mode whose one-step gap is $O(n^{-2})$, even with the optional longitudinal half-period generator. This is a walk, without the extra structure of the Wilson action.

In the Wilson case the remaining problem is to control the disagreements in (3), or the single correlation in (2), on the **original** wall law. A small fraction of observed links and site reflection symmetry alone do not bound either quantity uniformly away from the gapless regime.
