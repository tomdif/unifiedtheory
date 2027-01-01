# Continuous spatial translations from rational Wilson traces

26 December 2026 · Proof for review · [Rectangular limit](WILSON_PERIODIC_TRACE_LIMIT.md) · [Bulk subtraction](WILSON_UNIFORM_BULK_LIMIT.md) · [Diagonal transfer](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights)

## 1. The issue and the result

Assume the rectangular convergence and integer-multiplicity spectrum of the first two links at fixed $u$. Use a common fine Wilson coefficient throughout each comparison. The additional input is the ordinary positive diagonal transfer for this same lattice action, not continuous rotation invariance. Start with integer periods rounding to real lengths in units $d=2^n$. Throughout, subtract the true bulk in the exponent, **including on a shifted torus**. Write $T$ for time, $X$ for one spatial length, and leave the two other spatial lengths fixed and implicit.

Consider traces with a translation by a fixed rational fraction $\theta$ of $X$ in the time closing. Only use meshes with the corresponding integer shift. These traces have common subsequential limits simultaneously for all rational fractions, with convergence on compact real lengths. A priori the finitely many states at a limiting energy could carry discontinuous characters of $\mathbb Q/\mathbb Z$. For example specifying mutually consistent residues modulo every integer does not usually specify an ordinary integer.

**Result.** Every such common subsequential limit has, at each shape, the form
$$
      Z(X,T;\theta)=\sum_j b_j(X)^T\,e^{2\pi i k_j(X)\theta},
                           \qquad k_j(X)\in\mathbb Z .                \tag{1}
$$
Here $b_j=\exp(\eta_j)$ with the bulk-normalized exponents of [the pressure proof (5)](WILSON_UNIFORM_BULK_LIMIT.md#3-the-cylinder-the-thermal-function-and-an-obstruction). Omit zero entries. The multiset of $k_j$ on any isolated finite cluster of positive entries is locally constant while the cluster remains isolated. In particular the sum extends continuously in the translation fraction to the full circle. The assertion also holds for the three simultaneous translations, with $k_j\in\mathbb Z^3$ and the phase given by the dot product, as detailed in §6.

For one shift the essential comparison uses a **moving spatial length**. Reading a single shifted torus on the diagonal introduces an offset in the other spatial length. At fixed rational ratio of lengths it appears impossible to just erase this offset. Opposite orientations give a period for the offset as a function of the ratio. Uniform continuity in the clock removes it. The resulting exchange of axes acts on an infinitesimal translation by a scale factor incompatible with a nontrivial discontinuous character of finite multiplicity.

The order of the limits matters. First take the lattice limit for each fixed rational translation, then let the translation vary on the resulting family. This does not assert uniform convergence for arbitrary lattice shifts tending to zero, or bound the principal-zone integer momenta along the original sequence.

## 2. Limits at rational translations

For fixed $\theta=p/q$ in lowest terms with $q>0$ use period columns $(T,\theta X),(0,X)$ in the time-space plane, in physical units. Let $A p+B q=1$. The same lattice can be read with $X/q$ as clock, a spatial period $qT$ and a shift $AT$, by using columns
$$
                      (AT,X/q),\qquad(qT,0).
$$
The integer change of columns has determinant of modulus one. Thus the absolute value of the trace is bounded by the unshifted one at these periods, by dropping the unitary closing. The same is true in the original reading with clock $T$. In a spectator direction use that direction as clock and the shifted two-dimensional torus as part of the spatial lattice. The ordinary Wilson transfer there is positive: its crossing factor is the product of the positive one-link convolutions with gauge averaging, with the spatial plaquette weights in two halves. The unshifted-in-spectator trace at a real mesh clock is the original shifted trace, bounded above by dropping the time closing. These are identities for the same Wilson integral. The bulk subtraction multiplies each transfer by a positive constant independent of its clock.

We record a useful uniform estimate. Given a nonnegative transfer spectrum, possibly with a commuting unitary insertion of modulus one on each eigenvector, the trace as a function of a real clock $v$ is a sum of $c_i r_i^v$ with $r_i\ge0$, $|c_i|\le1$, absorbing the ticks per unit into $r_i$. When $\sum_i r_i^w\le C$ for a clock $w$ in a fixed compact positive interval, the sum is uniformly Lipschitz on clocks in a fixed bounded interval a fixed distance **above** $w$. For $r_i\le1$ use boundedness of $r_i^{v-w}|\log r_i|$, omitting zeros, and for $r_i>1$ use $r_i^w\le C$. It also has bounded holomorphic continuation on compact subsets of $\operatorname{Re}v>w$.

Apply this estimate in each of the four readings, with earlier admissible clocks near half the one under consideration. The rectangular bounds apply locally uniformly. This proves uniform continuity locally on the admissible grids for every fixed fraction. In $T$ the Lipschitz bound is independent of **all** fractions, by the original unshifted trace. Diagonal extraction on a countable dense set gives common continuous limits as asserted, for all rational fractions. The construction uses the full grids with the indicated divisibility, so changes in rounding on them do not affect the limit. One may also take any previous common extraction and further restrict it. Simultaneous divisibility by any fixed finite list of denominators can be imposed in choosing the rounded lengths, with vanishing change in physical lengths.

At fixed real lengths take the spatial periods divisible eventually by every fixed integer, with this requirement increasing sufficiently slowly. In a simultaneous eigenbasis of the transfer and translations, sort by decreasing transfer entry. Extract further for the residues on every fixed index with positive limiting entry and every finite denominator. The limiting phases are characters $\chi_j$ of $\mathbb Q/\mathbb Z$. The earlier-clock tail bound [of the trace proof (5)](WILSON_PERIODIC_TRACE_LIMIT.md#3-the-transfer-list-and-its-tails) permits passage to the limit for every $T>0$. Thus
$$
                         Z(X,T;\theta)=\sum_j b_j(X)^T\chi_j(\theta).
                                                                    \tag{2}
$$
For a fixed finite cluster at $X_0$ separated from the rest of the spectrum, let it stay separated in a small connected open box of spatial lengths. For each fraction the sum of its characters on the cluster is continuous there. Indeed one can take a continuous cutoff in the positive entries, supported away from zero, equal to one on the cluster and zero on all other entries throughout a smaller box. Divide by the entry, approximate uniformly by a polynomial on a common bounded interval, and multiply by the entry again. This uses (2) at finitely many positive integer clocks with error controlled by the uniform bound at clock one. At denominator $q$ the cluster sum has only finitely many possible values, so it is constant. This works on **one and the same** connected box for every $q$.

These sums fix the multiset of characters throughout the box. One can use orthogonality on a finite cyclic subgroup: given finitely many distinct characters choose witnesses distinguishing all pairs and then a common denominator for the witnesses. Restrictions to that cyclic group are distinct. This also shows independence from the auxiliary choice of simultaneous eigenvectors and extractions on a cluster.

## 3. Diagonal motion at fixed rational aspect

All lengths below are positive; a signed shift is allowed. For any positive rational $h=p/q$ in lowest terms, set $t=X/h-z$. For $X$ in a compact positive interval and sufficiently small $|z|$, we claim
$$
 \left|Z(X,t;z/X)-
     Z(t-z,X-hz;-hz/(t-z))\right|\le C_h |z| .                       \tag{3}
$$
Here and in this section first take $X,z$ rational; the other two lengths can be arbitrary. The right trace has spatial length $t-z$ and clock $X-hz$. The constant can depend on the compact bounds for all spectator lengths, **not** on the denominator of $z$.

To see this, use the original columns $g=(t,z)$, $s=(0,X)$. Their combination $p g-q s=(pt,-pt)$ is a primitive period along $d_-=(1,-1)$. Choose integers $A,B$ with $Aq+Bp=1$. The other column $Ag+Bs$ has coefficient $X/(2p)$ along $d_+=(1,1)$. Change both columns by
$$
               g'=g-zd_+=(t-z,0),\qquad
               s'=s-hzd_+=(-hz,X-hz).
$$
The $d_-$ period is unchanged, as is the closing component of $Ag+Bs$ along $d_-$. The diagonal clock changes by $-z/q$. The new columns read in the other axial direction give exactly the second trace in (3).

For the required uniform diagonal bound put $l=pt$, $w=l/(8pq)$. At integer ticks use [the two-height diagonal transfer (A4)–(A5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/return.md#3-a-second-positive-transfer-for-the-very-same-wilson-weights). A $01$ plaquette on the bisected wall factors by a four-dimensional Gaussian on the two quaternion chords, giving a transfer $AA^*$ and preserving the partition function. There are $2l v$ planar sites in length units at diagonal clock $v$, so the common bulk subtraction is linear in this clock. To bound the unshifted diagonal trace at $w$, subtract $8pq$ copies of $(w,w)$ from $(l,-l)$ and use the resulting ordinary period $(0,-2l)$. Dropping the axial closing of $(w,w)$ bounds the answer by the rectangular trace at $(w,2l)$. This is uniformly bounded by the rectangular hypothesis. The two diagonal clocks near $X/(2p)$ stay well above $w$ and in a fixed compact interval. Apply the Lipschitz estimate of §2. For each fixed set of rational data, use one length unit in ticks approaching $d$ in relative error and divisible by all required denominators and parities, including those of $w$ and of the diagonal closing. Such a choice is possible since the list is fixed **before** taking the mesh limit. This proves (3) with the claimed independence.

Spatial reflection gives $Z(X,T;-\theta)=Z(X,T;\theta)$ for this single displacement. No comparison in (3) interpolates two different spatial tori by supposing that their shifted spectra are already continuous in an infinitesimal translation.

## 4. Removing the spatial offset

Take any positive rational $\epsilon_m\to0$. Extract pointwise limits on the countable rational parameters $X,T>0$, $a,s\in\mathbb Q$:
$$
 H(X,a;T,s)=\lim_m
  Z\left(X+a\epsilon_m,T;\frac{s\epsilon_m}{X+a\epsilon_m}\right).
$$
These are bounded on compact sets of the positive lengths uniformly in **all** $a,s$, since each offset is fixed before taking $m\to\infty$. Their Lipschitz bound in $T$ is also uniform in $a,s$, by §2. In (3) take the spatial length $X+a\epsilon_m$, $z=\pm s\epsilon_m$, $h=X/T$. Change the two clocks by $O_{a,s,h}(\epsilon_m)$ to $T$ and $X$ respectively using the same Lipschitz estimate. Reflection gives both signs in
$$
       H(X,a;T,s)=H(T,a/h\pm2s;X,hs).                               \tag{4}
$$
Returning with $1/h$ shows that $a\mapsto H(X,a;X/h,s)$ has period $4hs$ on $\mathbb Q$.

In fact **every rational offset is a period**. For $s=0$ this follows from ordinary continuity. Otherwise for desired increment $A$ compare $h$ with $h'=h+A/(4sN)$ for positive integers $N$ large enough that $h'>0$. The periods multiplied by $N$ differ by $A$. Move from $a$ to $a+4hsN$ at clock $X/h$, change clock to $X/h'$, move back by $4h'sN$ at this new clock, then restore the old clock. The two clock changes cost at most $2C|X/h-X/h'|$, independent of the large intermediate offset. The result at $a-A$ is therefore identical on letting $N\to\infty$. In this argument $m$ went to infinity before $N$; no uniform bound in the denominator of $h'$ for (3) was used.

Define
$$
                       G(X,T,c)=H(X,0;T,c/X).
$$
By (4) and the just-proved independence,
$$
                  G(X,T,c)=G(T,X,c)\qquad(c\in\mathbb Q).            \tag{5}
$$
Consequently it is locally Lipschitz in **both** lengths on their rational grids uniformly in $c$. Notice the $X$ in the displacement and a second $X$ when this displacement is divided by the spatial period. In terms of (2) the fraction used in $G$ is $c\epsilon_m/X^2$.

## 5. Finite multiplicities rule out discontinuous characters

Fix a separated finite cluster on a connected interval of $X$ as in §2, keeping the other spatial lengths fixed. Let $\chi_1,\ldots,\chi_N$ be its constant multiset of characters. Suppose one of them is discontinuous. Discontinuity at zero supplies positive rational $\epsilon_m\to0$ for which its values stay away from one, using inversion if necessary. Make the extraction of §4 and additionally take limits
$$
                 \psi_j(c)=\lim_m\chi_j(c\epsilon_m)
                         \quad (c\in\mathbb Q,\ 1\le j\le N).
$$
Each $\psi_j$ is a character of the additive group $\mathbb Q$, and at least one is nontrivial. For rational $X$ in a smaller interval the functions
$$
                  c\longmapsto \sum_{j=1}^N\psi_j(c/X^2)               \tag{6}
$$
are continuous in $X$ in the **supremum norm over $c\in\mathbb Q$**. Indeed perform the polynomial cutoff of §2 before the limit. Its error is uniform in $X,c,m$ by the trace at time one. After the limit its polynomial approximants are linear combinations of $G(X,k,c)$ at finitely many positive integer clocks $k$. Equation (5) gives the required uniform continuity of each approximant.

Two different finite multisets of characters of $\mathbb Q$ give sums at distance at least one in this norm. Choose, for each pair among all distinct characters in the difference, a rational witness to their distinction. Take $r\ne0$ rational so all witnesses are integer multiples of $r$. The characters at $r$ are then distinct. The mean square of the difference of the sums on $r,2r,\ldots,Mr$ tends as $M\to\infty$ to the sum of the squares of the integer multiplicity differences, by the finite geometric sum. The assertion also holds for one character.

It follows that (6) gives the very same multiset for infinitely many distinct rational $X$ near an interior rational point. For a nontrivial $\psi_j$ the characters $\psi_j(\cdot/X^2)$ at distinct positive rational $X$ are all different: any nonzero rational difference of the scaling factors maps $\mathbb Q$ onto itself. This contradicts finiteness. Thus every original character of the cluster is continuous on $\mathbb Q/\mathbb Z$. The same reasoning applies on an interval around any real $X$, since the character multiset on that interval is constant already by §2. A continuous character extends by uniform continuity to the circle, where it is $e^{2\pi i k\theta}$ for some integer $k$. For instance one can take a continuous local argument at zero, which is locally additive and hence linear, then use periodicity. This proves (1).

## 6. Several directions and dependence on shape

For simultaneous rational closing fractions $\theta_i$ use the ordinary time bound as before. To vary $X_i$ with fraction $p/q$, use the same two new generators as in §2. The spatial period $qT$ now has the residual shifts $q\theta_j X_j$ in the other two spatial directions. The $X_i/q$ clock has a fixed unitary closing on that spatial torus. Drop it at the earlier clock, then drop the residual shifts using $qT$ as clock. This gives an ordinary rectangular bound independent of all lengths locally for fixed denominators. When $\theta_i=0$ one may just read in direction $i$. This proves the same compact extraction for all rational simultaneous shifts. At each shape extract simultaneous translation eigenvectors as in §2. Their restrictions to each axis have just been shown to be integer characters. A character on the product is determined by those restrictions, so the joint labels are integer vectors. The cutoff argument uses orthogonality on a finite product of cyclic groups to give local constancy of the joint multiset on each isolated cluster.

Continuity of the full shifted sum, including real fractions and variable lengths, follows by retaining a finite number of clusters and bounding the uniform tail by an earlier ordinary clock. More explicitly, group finitely many distinct positive entries at a base shape with all their multiplicities. At nearby shapes each cluster sum differs from its common base entry raised to the clock times its character sum by at most the sum of the deviations of the individual powers. This tends to zero by continuity of the ordered list. The finite character sums are continuous in the shifts. This gives a strongly continuous translation group on the abstract Hilbert space with basis the listed levels, by diagonal action and density of finite vectors. It commutes with the energy operator. It gives no local field algebra and imposes no relativistic dispersion relation.

Uniqueness on the dense subgroup of dyadic fractions would now imply uniqueness on **all** fractions, because (1) is continuous. The argument needed only rectangular convergence for existence of the subsequential readings and for exclusion of discontinuous characters. Identification of the dyadic readings for the Wilson sequence is a separate step.

