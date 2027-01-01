# Sparse sign checks and two stationary Wilson posteriors

Research draft · [Neutral comparison](WILSON_NEUTRAL_CLOSURE.md) · [Continuous exchange](WILSON_INCREMENT_DYNAMICS.md) · [Finite checks](scripts/wilson_adjoint_dynamics.py) · [Data](data/wilson_adjoint_dynamics.json)

**Result for review.** On the growing physical cubes one can use two genuine stationary posteriors at a finite resolution. A connected disagreement reaching the middle is uniformly unlikely given **one** typical path, even for the posterior with its two Perron boundary factors. The new ingredient is a sparse family of spatial square parities and an injection that leaves the boundary weights exactly unchanged. The number of parity bits on a whole slab can be smaller than the number of links on one cut by an exponential factor in the coupling.

This gives an all-state neutral spectral estimate on the original stationary ensemble. There is no rejection, replacement, free boundary lift or extra test bit in the observation. The observation does include the indicated parities. The estimate controls the loss of the unobserved variables, while separation of the first two eigenvalues of the observed kernel at physical sizes remains open. In particular this does **not** prove a continuum gap.

## 1. A finite observation

Use the isotropic four-dimensional $SU(2)$ action $b\sum_p s_p$, $s_p=1-\operatorname{Re}U_p$ with half trace $\operatorname{Re}$, on the stationary infinite-time cylinder of spatial volume $V=n^3$, $8\mid n$. Assume
$$
        3\pi^2/11\le (\log n)/b\le C_*<\infty .
$$
Write $P$ for the Perron Markov transfer on the space of spatial gauge and flat-sign invariant functions, $1=q_0>q_1\ge\ldots\ge0$ for its spectrum and $\mathcal E(f)=\langle f,(I-P)f\rangle$. All bounds below hold for sufficiently large $b$ depending only on the displayed fixed parameters.

Fix $A>0$, an integer $1\le R\le e^{b/16}$, and set
$$
 m=\lceil (A+3C_*+10)b\rceil,\quad
 J=\lceil10^6 R(1+\log(nb))\rceil,\quad
 L=8m+J+1,\quad h=L+1,\quad \epsilon=e^{-Ab}.
$$
For an integer $r$, let $B_r$ be the closed slab $[-r,r]$ including the spatial links on both ends. Use the following observation $O$ of $B_L$.

1. Record a cell for each adjoint link in $SU(2)/\{\pm1\}$ in the ordinary redundant Haar coordinates. Use cells of radius $\rho=2^{-20}/\sqrt b$ on $B_{4m}$ and radius $\rho_0=2^{-10}$ elsewhere in the round quotient distance. Choose one quaternion center per cell, and write $U_e=(-1)^{\sigma_e}z_e$, with $z_e$ near that center. A maximal separated net and Voronoi partition suffice. The alphabets have sizes $O(b^{3/2})$ and $O(1)$ respectively.
2. Partition each spatial coordinate circle into $\lfloor n/R\rfloor$ consecutive intervals of lengths between $R$ and $2R$, calling the left endpoints anchors. Use the $R$ product grids obtained by translating all three coordinates simultaneously by $l=0,\ldots,R-1$. On every spatial cut with $8m\le |t|\le L$, record
   $$
                     \sum_{e\in\partial S}\sigma_e\pmod 2
   $$
   for every coarse grid square $S$ in every grid, including rectangular ones. The perimeter uses the original fine links.

Thus $h=O_{A,C_*}(Rb)$ and there are $O_{A,C_*}(V b/R)$ **extra sign bits** in total. Most links of a long slab are read at fixed angular precision. Individual cells depend on the coordinate frames. Conditional on any endpoint orbit the observation uses the ordinary Haar frame randomization. It is also invariant under extending a spatial flat sign change constantly in time, since its signs are read on contractible loops only.

Read another slab in reverse time, with centers separated by $2h+d$, $d\ge1$. Write $R_d$ for conditional expectation of the second observation given the first in the stationary pair law. It is a positive semidefinite reversible Markov matrix. For its ordered eigenvalues $\lambda_i$, padded by zeros, one has
$$
 \boxed{\qquad
       1-q_i^d\ \le\ 1-\lambda_i\
        \le (1+28h/d)(1-q_i^d)+12\epsilon .
       \qquad}                                                     \tag{1}
$$
The matrix is formed from one pair. Overlapping moving observations need not have the Markov property.

For example, take $R=\lfloor e^{b/16}\rfloor$, $d=\lceil b h\rceil$, $A>C_*+2$. There are $O(V b e^{-b/16})$ parity bits. On every interval $I$ of [test N21](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) in the stated range, the test is unchanged on replacing $n(-\log q_1)$ by $(n/d)(1-\lambda_1)$. Indeed $n/d$ grows exponentially and $1-q_1^d$ lies between $(1-e^{-1})\min(1,-d\log q_1)$ and $\min(1,-d\log q_1)$. Also $n\epsilon/d\to0$. This choice trades a longer duration for fewer sign bits.

## 2. A filling bound from translated grids

Use cochains over $\mathbb F_2$. A spatial two-cochain $D$ is closed if its sum on every three-cell boundary vanishes. Suppose its sum on the fine faces of every coarse square in §1 vanishes. Then there is a one-cochain $\eta$ with
$$
                    d\eta=D,\qquad |\eta|\le 12R\,|D|,            \tag{2}
$$
where bars count support. This statement includes cochains crossing the periodic seams.

For a fixed grid retract coordinate $i$ to the left anchor of its interval. On fine edges this sends a parallel edge either to zero or to the full oriented interval between anchors, and a transverse edge to its translate. On higher cubes use the product of these chain maps. Retract coordinates $1,2,3$ in order. The chain homotopy $H$ on an edge is the sum of the strips swept at each stage, with the previous retractions already applied. In a parallel direction the strip is zero. Algebraically the one-coordinate homotopy sends a vertex to the interval from its anchor to that vertex and an edge to zero. Tensoring with identities and summing after previous retractions gives
$$
             \partial H+H\partial=I+\pi
$$
for the final retraction $\pi$. Each projected fine face is zero or a coarse square. Therefore $\eta(e)=D(H e)$ gives $d\eta=D$ on fine faces by closedness and the assumed parities.

Here is the support estimate. At the $i$th stage a fixed face in directions $i,j$, $j\ne i$, can occur only for input edges in direction $j$. There are at most $2R$ choices of the original $i$ coordinate, and at most one choice of the $j$ coordinate, even if a previously collapsed $j$-edge has become an interval. The remaining coordinate is either unchanged or already retracted. In the latter case there are at most $2R$ choices and the face must lie at an anchor in that coordinate. A fixed vertex is an anchor for at most one of the $R$ translations because anchors are separated by at least $R$. Thus averaged over translations the number of uses per face at each stage is at most $4R$. Summing the stages and then the support of $D$ proves (2) for at least one grid. The choices may be made deterministically.

## 3. Local costs and a typical first path

Join faces in $B_L$ when they share a link or occur in one elementary three-cube. Call this the ordinary graph. Its degree is at most 40. Form a larger graph $\Gamma$ by also joining all fine faces in each recorded coarse square. Its degree is bounded by
$$
                         \Delta=40+4R^3
$$
since each face belongs to at most one such square per translation. Call a path $U$ good when every $\Gamma$-connected set $C$ of at least $m$ faces obeys
$$
                        \sum_{p\in C}s_p(U)\le |C|/4 .            \tag{3}
$$
This event is used only in the proof.

For any prescribed $j$ faces the kernel from $-h$ to $h$ marked by failure of (3) on those faces has norm at most
$$
                   \exp[-bj/4+C j\log(2+b)] .
$$
The [marked transfer estimate](WILSON_NEUTRAL_CLOSURE.md#2-the-rejected-kernel-is-small) applies without a geometric connectedness assumption. In brief, trace even powers of the marked kernel times its adjoint, erase the marked prices after extracting their action cost, and use site reflections in the four-cell decomposition. At most $4j$ cells per copy have deleted prices. Their fully repeated integrals are at most one, while restricting every link to a $1/\sqrt{2+b}$ cap bounds the inverse original partition per cell by $(2+b)^C$. Padding gives disjoint lists, and the unmarked normalized trace root tends to one. This bound is on the full physical space.

There are at most $6V(2L+1)(4\Delta)^{j-1}$ candidate sets. Choose the root of a spanning tree, its rooted ordered shape (at most $4^{j-1}$ choices by encoding each downward and upward step), and one neighbor per tree edge. Since $\log(4\Delta)\le 3b/16+O(1)$, summation by positive kernel domination bounds the norm of the failure kernel by $e^{-bm/32}\le\epsilon$. In particular, with $f_t=f(X_t)$,
$$
         \mathbb E[{\bf1}_{U\ {\rm bad}}|f_0|^2]
                 \le4h\mathcal E(f)+2\epsilon\|f\|^2 .             \tag{4}
$$
For real $f$ put $a=(f_{-h}+f_h)/2$, $c=(f_{-h}-f_h)/2$. Use $a^2=f_{-h}f_h+c^2$, the marked norm for the product and the unmarked mean of $2[(f_0-a)^2+c^2]$ for the rest. Each endpoint squared difference has mean at most $2h\mathcal E(f)$. Real and imaginary parts give the complex case.

## 4. A sign injection including both Perron weights

Fix a good $U$ and draw $\widetilde U$ from the **stationary** conditional law given $O(U)$. Write $\widetilde U_e=(-1)^{\widetilde\sigma_e}\widetilde z_e$ and $D=d(\sigma+\widetilde\sigma)$ on slab faces. A face of $D$ is called disagreeing. There
$$
               \operatorname{Re}\widetilde U_p
                      \le -\operatorname{Re} U_p+8\rho_0          \tag{5}
$$
by telescoping the four near-center products. Every coarse square has even intersection with $D$.

Uniformly in this $U$ the probability of an ordinary connected set $S$ of $m$ faces touching a middle spatial link and having at least $m/2$ disagreeing faces is at most $e^{-bm/32}$. We give the argument since simply conditioning on two stationary endpoints in a free sign injection would leave an uncontrolled density ratio.

Suppose such an $S$ exists. For $r=8m,\ldots,8m+J$, let $D_r$ be the union of all components of the induced disagreement graph $\Gamma|_{D\cap B_r}$ meeting $S$. Put $C_r=S\cup D_r$, $a_r=|C_r|$. Then $C_r$ is connected in $\Gamma$, $|D_r|\ge a_r/2$ and $C_r$ increases with $r$. Every elementary three-cube of $B_r$ sees an even number of $D_r$ faces, because the disagreeing faces of that cube are joined. The same holds for each recorded square in $B_r$. For some $8m<r\le8m+J$,
$$
             |D_r\cap\{\text{spatial faces at }-r,r\}|
                     \le a_r-a_{r-1}\le a_r/(1000R).             \tag{6}
$$
The first inequality holds because $S$ lies within $m+2$ of time zero. If the second always failed, $\log(a_{8m+J}/a_{8m})>J/(1000R)$, impossible since $a_r\le6V(2L+1)$ and $R\le n$.

Use (2) to choose primitives $\eta_-,\eta_+$ of the two end restrictions of $D_r$. Their combined support is at most $12a_r/1000$. Extend the lower primitive inside $B_r$ to a primitive $\alpha$ of $D_r$. Explicitly take the temporal entries zero and propagate the spatial entries by the prescribed temporal faces. Closedness on the three-cubes propagates the spatial face equations. At the upper end $\alpha|_r+\eta_+$ is flat, and at the lower end $\alpha|_{-r}+\eta_-$ is zero. On all cuts strictly outside $B_r$ extend by the corresponding flat field constantly in time, with temporal entries still zero. Thus
* $d\alpha=D_r$ in $B_r$,
* at the two crossing steps the only changes are temporal faces corresponding to $\eta_\pm$,
* beyond them $d\alpha=0$, and the two actual ends of $B_L$ change by flat signs.

Multiply $\widetilde U$ by $(-1)^\alpha$. The recorded adjoints stay fixed, and all recorded square parities stay fixed because the selected components sum evenly on each such square. The stationary slab density has the two Perron factors and spatial half prices at the ends. These are unchanged by the flat signs there. The interior prices in (5) have full weight, and any crossing price costs at most $2b$. For fixed $r,C_r,D_r$ choose the same primitive on every path in the event. The map is injective, preserves the underlying Haar measure and the observation, and its old to new density ratio is at most
$$
 \exp\{-2b[(1-8\rho_0)|D_r|-a_r/4-12a_r/1000]\}
                           \le \exp(-b a_r/3).                     \tag{7}
$$
Here the action charge used (3) on $C_r$, including the connecting faces of $S$. The image need only satisfy the observation. For size $j=a_r$ sum over at most $6V(2L+1)J(4\Delta)^{j-1}2^j$ records of $r,C_r,D_r$. The ratio (7) proves the stated bound for all large $b$. The argument never needs to condition on goodness of the second path.

## 5. An all-state estimate for the continuous observation

Under the stationary law draw two independent paths given $O$. Inside $B_{4m}$ use the [continuous residual exchange](WILSON_INCREMENT_DYNAMICS.md#3-swapping-continuous-residuals). Mark every disagreeing face open. For an agreeing face split its paired Boltzmann factor $w$ as
$$
      w_{\rm closed}=\min_{T\subset\partial p} w(T),\qquad
      w_{\rm open}=w-w_{\rm closed},
$$
where $T$ swaps the $z,\widetilde z$ variables on the indicated links keeping the two signs. Sample marks independently given the paths, proportionally to these factors. Half trace is multilinear in the four quaternions, with conjugation on reversed links. On agreeing faces the two sign products coincide. Expanding the sum of the two traces about the first lift cancels all constant and linear changes under partial swaps. Each higher mixed subset of increments contributes at most $(2\rho)^j$ in degree $j$. Thus
$$
   \mathbb P(\text{open at an agreeing face}\mid U,\widetilde U)
           \le b\sum_{j=2}^4\binom4j(2\rho)^j\le72b\rho^2 .
$$

Let $F$ be the event that an open component in the **ordinary** graph touching a middle spatial link has size at least $m$. Such a component contains a connected set $S$ of exactly $m$ open faces touching such a link. For any good first path, §4 handles the case with at least $m/2$ disagreements. Otherwise at least $m/2$ agreeing faces had to open. The ordinary doubled tree traversal bound gives
$$
  \mathbb P(F\mid U)
    \le e^{-bm/32}+C V (40^2\sqrt{72b}\,\rho)^m
    \le\epsilon \quad\text{on good }U ,                           \tag{8}
$$
since the base in parentheses is less than $1/64$. Here $\mathbb P(F\mid U)$ uses the second posterior and the marks. The first path may include all times outside the observed slab.

On $F^c$ select all open components touching middle spatial links. Exchange the residuals on every edge incident to a selected face and on all middle spatial links. The disagreeing faces in each selected component form a closed two-cochain, by the three-cube adjacency and the distance to the boundary. Enclose each such component in a small four-box with a cell of margin. This is possible inside $B_{4m}$ without wrapping because each has fewer than $m$ faces and $n\gg m$. Take a deterministic primitive vanishing on the box boundary and extend by zero. This uses $H^2(\mathrm{box},\partial\mathrm{box};\mathbb F_2)=0$. Multiply both paths by the sum of these primitive signs.

The common observation stays fixed, including the distant parity checks. Disagreements and marks are unchanged. At selected disagreeing faces both sign products and the full residual products exchange. On selected agreeing faces the full residual exchange preserves the open weight. A closed factor is invariant under arbitrary partial residual exchanges, and an unselected open face has no swapped edge by the adjacency rule. The paired density including marks and both posterior normalizers is therefore preserved. This is an involution depending on unchanged marks and discrepancies. At time zero the first new field and the second old one differ by flat signs, since the sign primitive changes every disagreeing middle spatial face. Hence the two neutral values $f_0,\widetilde f_0$ exchange while $f_{-h}$ stays fixed.

On $F^c$ the exchange and a triangle estimate through $f_{-h}$ now give
$$
   \mathbb E[{\bf1}_{F^c}|f_0-\widetilde f_0|^2]
                  \le4\mathbb E|f_0-f_{-h}|^2\le8h\mathcal E(f).
$$
On $F$, by symmetry, (4) and (8),
$$
 \mathbb E[{\bf1}_F|f_0-\widetilde f_0|^2]
 \le4\mathbb E[{\bf1}_F|f_0|^2]
 \le16h\mathcal E(f)+12\epsilon\|f\|^2.
$$
In particular for every square-integrable neutral state,
$$
 \boxed{\quad
  \mathbb E\operatorname{Var}(f_0\mid O)
       \le12h\,\mathcal E(f)+6\epsilon\|f\|^2 .
 \quad}                                                            \tag{9}
$$
This is where the one-sided uniform estimate matters. A small **mean** probability for the switch to fail would leave a tail of $|f|^2$ on arbitrarily rare cuts.

Let $J_+F=\mathbb E[F(O)\mid X_h]$. This maps to the neutral space by the padding, gauge averaging and flat-sign invariance in §1. It fixes constants in both directions. The endpoint estimator $\mathbb E[f_0\mid O]$ in (9) yields
$$
          I-J_+J_+^*\preceq28h(I-P)+12\epsilon I .
$$
The two slab factorization and time reversal give $R_d=J_+^* P^d J_+$. Apply the last inequality between two copies of $P^{d/2}$, using $x^d(1-x)\le(1-x^d)/d$ for $0\le x\le1$. The resulting Gram matrix on cut states has the same nonzero spectrum as $R_d$. Min–max gives (1).

## 6. A parity-free result at the inverse-box scale

There is a distinct tradeoff. **Omit every sign bit**, take $J=20\,000\,000 n$ and keep the same $m,L,h$ formulas and the two adjoint resolutions. Then (1) and (9) still hold. This gives a comparison on the scale $h=O(n)$ using ordinary finite adjoint observations alone. In particular with $d=n$ a positive lower bound for $n(1-q_1)$ is equivalent to a positive lower bound for the observed gap, in the sense of uniform positive lower limits. Here $n/d=1$ so this result does not preserve the exponential margin in N21.

To prove it, first consider any **exact** spatial two-cochain of support $u$. It has a primitive with support at most
$$
                    20\min(u^2,\sqrt{V u}).                       \tag{10}
$$
For $0<u<n$, take the dual one-cycle and split its edges into circuits. Each lifts to a closed lattice circuit by its length. Commute adjacent steps along different axes until each coordinate's steps are grouped and cancel inverse steps. Each commutation costs a dual square. Projecting back and adding over circuits costs at most $u^2$. For $n\le u\le V$ take $l=\lfloor\sqrt{V/u}\rfloor$ and use §2 at grid width $l$, allowing a single interval per circle if necessary. Without any recorded parities the strip construction gives a primitive of $D+\pi^*D$ with support at most $12lu$ for a suitable translation. For any primitive $\eta_0$ of $D$, the correction $\pi^*\eta_0$ is supported only on edges crossing a grid division, at most $3V/l$ of them. The sum costs at most $18\sqrt{V u}$. For $u>V$ the total number $3V$ of spatial links suffices. This proves (10), including the zero case.

Use the ordinary graph alone for (3). In §4 retain as seeds, in addition to $S$, **all** components of $D$ in $B_{8m}$ with nonzero absolute second cohomology class. For $r\ge8m$ include in $D_r$ every component meeting any seed. A nonzero-class component has at least $n$ faces since it pairs oddly with all $n$ parallel translates of some coordinate two-torus. Every nonzero-class component at radius $r$ meets a nonzero-class seed, since restriction to $B_{8m}$ induces an isomorphism on second cohomology and the restriction is a union of whole components there. Consequently $D_r$ is exact. Indeed the full $D$ is exact on $B_r$ and every omitted component is exact. The same holds on each end slice. Each connected piece of $C_r=S\cup D_r$ now has at least $m$ faces and all pieces disjoint from $S$ have at least $n$. Thus (3) still holds on their union. The support sizes $a_r$ remain nondecreasing.

If the combined end support of $D_r$ is $w$, (10) gives a total filling price in links at most $40\min(w^2,\sqrt{Vw})$. There is a radius $8m<r\le8m+J$ at which this is at most $a_r/100$. Otherwise at every step
$$
 a_r-a_{r-1}\ \ge w\
     >\max\left\{\sqrt{a_r/4000},\ \frac{a_r^2}{16\,000\,000 V}\right\}.
$$
While $a_r\le n^2$, its square root grows by more than $1/128$ per step. After the first crossing of $n^2$, its reciprocal decreases by more than $1/(16\,000\,000 V)$ per step. This contradicts the prescribed $J$.

The same flat extension now gives (7), with $1/100$ in place of $12/1000$. To count the possibly disconnected $C_r$ of size $j$, partition its size into an ordered list in at most $2^j$ ways. There are at most $1+j/n$ roots, each with at most $6V(2L+1)$ choices, and at most $160^j$ choices of the ordinary rooted trees after fixing the roots and sizes. Thus including the choice of radius and subset $D_r$, the log count is $O(\log n+j+j(\log n)/n)$. This fits the same exponential estimate as in §4. All other steps are unchanged. The two-sided posterior here conditions only on adjoint cells, with every path kept at its original probability.


## 7. Scope and checks

No smallness of $1-q_1$ is assumed. The constants in (1) are uniform for all indicated spatial sizes, including at exponentially many links. With exact adjoints the continuous swap cost disappears, and the same proof only needs a fixed sufficiently large $m$ depending on $A,C_*$. The shorter duration of §1 uses the extra square parities. Section 6 removes them at the longer duration. The bound gives no contractivity estimate for the observed chain itself. Simply bounding its dimension or treating its labels as independent would not supply N21.

Run `python3 -B scripts/wilson_adjoint_dynamics.py` for the deterministic [record](data/wilson_adjoint_dynamics.json). It checks the spatial chain homotopy and averaged strip counts on nonuniform periodic grids, a four-dimensional truncation and flat extension including both crossing steps, and the numerical inequalities used above. These finite tests do not estimate a physical transfer eigenvalue.

