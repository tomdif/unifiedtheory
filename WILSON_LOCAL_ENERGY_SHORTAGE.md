# A shortage of local transition weight would suffice

26 December 2026 · Proof for review · [Column coupling](WILSON_COLUMN_COUPLING.md) · [Sums inside invariant components](WILSON_CONDITIONAL_BOXES.md) · [Earlier count test with point words](WILSON_DEFICIENT_MOMENTA.md)

## 1. A test with approximate holes

Use the ordinary Wilson cubes, transfer and pressure hypotheses and ordered limits of the first link, and its notation for columns and momenta. Take **one** real bounded reading $|F|\le1$ of fixed physical support in strictly positive time, allowed to vary with the regulator. Include the separated products
$$
                      F_r=F\,\tau_{r e_1}F,\qquad r=1,2,\ldots
$$
along one spatial direction. All have the same time slab of $w$ ticks with the same padding. For any open interval $J$ put
$$
      b_{jq}(L,J)=P^3\sum_{i:k_{ij}=k_q,\ E_{ij}\in J}
                   |A(L)_{ij}|^2\lambda_j^{-2w}.                       \tag{1}
$$
Consider $0<u<v<\pi$, $0\le\alpha<\beta<v$, $B=\{k:\alpha<|k|<\beta\}$. Take a fixed width $0<d<v-u$, tolerances $\epsilon_{P,D}\ge0$ tending to zero and numbers of readings $R_{P,D}$ tending to infinity in the ordered limits. Define a fraction $h_j$ of the cells centered in $B$ by counting those for which
$$
 \begin{gathered}
   \text{there is an open interval }J\subset(u,v)
              \text{ of length }d\text{ with}\\
             \sum_{r=1}^{R_{P,D}} 2^{-r} b_{jq}(F_r,J)
                                     \le \epsilon_{P,D}.             \tag{2}
 \end{gathered}
$$
Here $R_{P,D}=\lfloor\sqrt P\rfloor$ suffices. The same result holds for any positive fixed weights in place of $2^{-r}$. Neither the interval nor its center has to be fixed in advance. Put
$$
        m_d=\tfrac12\sqrt{(u+d)^2-\beta^2}\qquad(u+d>\beta).
$$
For a stronger test near the top of the band one can restrict $J$ to start at or above a fixed higher $u$. The exact-count version below has a different threshold.

Let $L_m=\{(E,k): E>0,\ E^2-|k|^2<m^2\}$ on the forward cone. Take any common extraction on which the box laws have their conditional spectra, and the statistics $h_j$ converge in distribution to $h$. Then
$$
 \boxed{\displaystyle
   \Pr(h=0)\ \ge\
       \Pr\{\nu_F^\omega(L_{m_d})>0\}\ \ge\ \nu_F(L_{m_d}).}          \tag{3}
$$
Here $\nu_F$ denotes the unconditioned finite-energy measure with no renormalization. The last bound uses $|F|\le1$. In particular the lower limit of $\Pr_p(h_j<\eta)$ exceeds or equals the right side for every fixed $\eta>0$, along that extraction. One can use a countable family of $F$ with the same test by summing their nonnegative terms with positive weights, taking more and more terms with each fixed one eventually included. The middle event then becomes the union over the family. For an arbitrary bounded reading rescale its terms and its mass by the square of the common sup bound.

Variant with **one reading only**. If $u<\alpha$, use $b_{jq}(F,(u,v))\le\epsilon_{P,D}$ as the cell condition. Equation (3) holds with
$$
                            m=\sqrt{v^2-\beta^2}.
$$
There is no interval selection or product in this variant.

## 2. Exact counts as a special consequence

Let $N_{jq}$ count distinct signed energy differences in $(u,v)$ for $k_{ij}=k_q$, and count the cells with $N_{jq}\le M$ in $h_j$, with $M$ any fixed nonnegative integer. One can restrict the enumeration to the sector of $j$ for readings preserving that sector. Then (3) holds with
$$
        m_*=
       \begin{cases}
          \sqrt{v^2-\beta^2} & M=0\ \text{and }u<\alpha,\\
          \tfrac12\sqrt{v^2-\beta^2} & \text{otherwise}.
       \end{cases}                                                   \tag{4}
$$
Here the event in the middle can test **all** the readings on a common countable extraction. There is no factor of $1/(M+1)$ in the mass threshold.

Consequently the following purely transfer-matrix condition would suffice to exclude the indicated light spectrum for **every** uniformly bounded local reading on every extraction:
$$
     \lim_{\eta\downarrow0}\limsup_{P\to\infty}\limsup_{D\to\infty}
                              \Pr_p(h_j<\eta)=0.                      \tag{5}
$$
The same holds on a prescribed ordered subsequence if (5) holds there. In a trivial invariant field any nonzero weight below the threshold forces $h_j\to0$ in probability along the extraction. This assertion needs triviality only for the limiting law of the chosen countable readings and their translates. An equilibrium mixture can have a positive mean shortage and still have a component with light states.

## 3. Passing the adaptive cell test to the limit

Use [the coupling (2)–(3)](WILSON_COLUMN_COUPLING.md#1-result), with the statistics $h_j$ and the following countable list of profiles. For each interval $I$ with rational endpoints strictly in $(u,v)$ choose $0\le\phi_I\le1$ continuous, positive on $I$ and zero off it. Include the profiles of $F$ and all $F_r$ for these tests, and also use $(u,v)$ itself. By taking a further extraction and a common realization of the converging random records on a Polish space, we may assume the fractions and the strong $L^1(dk)$ profiles converge almost surely. This uses only the Skorokhod representation theorem for the **laws of the records**. Passing to a further subsequence with summable errors in probability on increasing finite lists gives convergence of all profiles pointwise for almost every $k$ for almost every record sequence. For example use the expected integral of the pointwise error truncated at one, which tends to zero by bounded convergence and $L^1$ convergence. Statements depending only on the limiting record can then be used in the coupling.

Here are explicit necessary properties of that record if $h>0$. In the approximate test a counted cell has an interval as in (2). There is a positive-volume subset of $B$ at which **all** limiting product profiles vanish for every rational subinterval of some open $J_k\subset(u,v)$ of length $d$. For the count test there is a positive-volume subset at which one cannot have $M+1$ disjoint rational intervals each with a positive limiting profile for some product. The product index may be different for each interval. In the one-reading test the limiting $F$ profile on $(u,v)$ must vanish on a positive-volume subset.

To check these implications without carrying any extra lattice variables in the record, use the cellwise necessary conditions on its nonnegative profiles.

* For (2) there is a center parameter, equivalently $a\in[u,v-d]$, such that $2^{-r}g_{j,F_r,\phi_I}(k)\le\epsilon_{P,D}$ for every retained $r$ and rational interval with $\overline I\subset(a,a+d)$. The set of admissible $a$ is closed, since a violation excludes an open set in $a$. Existence is measurable by compactness and the countably many constraints, or by testing finite subcovers.
* For the count test no $M+1$ disjoint rational intervals have positive profiles at that cell, even with different product indices. The one-reading test gives the corresponding single upper bound on the profile. For $M=0$ also use the original $F$.

The union of cells on which the necessary condition holds has normalized volume at least $h_j$ times the volume of the cells centered in $B$. Intersect with $B$, losing $o(1)$ from the boundary. These volume inequalities involve only the records (with the deterministic cutoffs). They therefore hold in the common realization. The limsup of the sets has volume at least $h|B|$ by reverse Fatou. At any point of simultaneous convergence in this limsup, pass to a subsequence of recurrent indices, taking an accumulation point of $a$ in the first case. Every closed subinterval strictly inside its limiting interval lies inside the chosen intervals eventually. This gives exactly the asserted necessary conditions on the limiting record. These conditions are measurable by the same compactness or countable tests.

## 4. Required population on a light component

Work on a coupled pair $(z,\omega)$ outside the null sets of the box and coupling results. If $\nu_F^\omega(L_m)>0$, take a positive-energy support point of invariant mass $m_0<m$. By [the sum result](WILSON_CONDITIONAL_BOXES.md#4-separated-products) the closed union of the product supports contains all future timelike shells of mass $>2m_0$. Thus for almost every $k\in B$ the following holds:
$$
 \begin{gathered}
     \text{Each rational interval }I\subset(u,v)\text{ meeting }
           (\sqrt{4m_0^2+|k|^2},v)\\
        \text{has }g_{z,F_r,\phi_I}(k)>0\text{ for some }r .
 \end{gathered}                                                       \tag{6}
$$
Indeed at any such $k$ choose an energy strictly in the intersection. By closure there is a product with positive weight in an open mass-squared interval about the chosen invariant and small enough that every mass there gives an energy in $I$ throughout a neighborhood of $k$. Use [angular continuation (1)](WILSON_ANGULAR_CONTINUATIONS.md#1-statement) for that product. Its conditional density with multiplier $\phi_I$ is positive almost everywhere in that neighborhood. Open balls and mass-squared intervals with rational data suffice, so all the exceptions in $k$ can be removed simultaneously. Finally (3) of the coupling transfers positivity to the corresponding random profile. No pointwise density at the originally specified momentum is assumed.

For the approximate test $m_0<m_d$ implies $\sqrt{4m_0^2+|k|^2}<u+d$ throughout $B$. Every length-$d$ interval in the test therefore contains a rational interval as in (6), contradicting the first necessary property of §3 if $h>0$. In the general count case $m_0<m_*$ implies the same root is strictly less than $v$. There are $M+1$ disjoint rational intervals in the available open range. This contradicts the second property. For the one-reading variant or the improved $M=0$ count case, the point of mass $m_0<\sqrt{v^2-\beta^2}$ itself gives energy strictly inside $(u,v)$ for every $k\in B$. Use the density result for $F$ directly in an open mass-squared neighborhood, including zero if necessary. Again $h>0$ is impossible.

Thus on the coupled event of light weight the limiting record has $h=0$. This proves (3)–(4). The assertion using $\eta$ follows by the open-set inequality for convergence in law. For (5) argue by contradiction on an extraction with positive light weight, retaining that weight and extracting the records further. In particular for every fixed physical support size and $0<e<v'<m_*$, (5) for exact counts forces
$$
        \limsup_{P\to\infty}\limsup_{D\to\infty}\ 
                \sup_{|F|\le1}\nu_{F,P,D}\{e\le E\le v'\}=0.
$$
If this failed one could select near maximizers. Momentum tails at bounded energy are tight by [the first cone estimate](WILSON_MOMENTUM_UPPER.md#1-what-the-bound-excludes), so a positive mass on this closed band would survive on an extraction, contradicting (3). This last uniform assertion is about the signed-difference measure of bounded local readings under the indicated support, padding and any sector restrictions.

The tests still need a Wilson estimate producing the shortage. They exclude positive-energy spectral weight, with no assertion about the uniqueness of the zero-energy component, the survival of a nonconstant field, or density of these readings in a continuum Yang–Mills reconstruction.
