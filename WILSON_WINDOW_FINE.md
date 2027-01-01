# An exact fine momentum test with a growing number of insertions

31 December 2026 · Conditional proof for review · [Window estimates](WILSON_WINDOW_QUANTILE.md) · [Absolute congruence classes](WILSON_WINDOW_SECTOR.md) · [Finite checks](scripts/check_wilson_window_fine.py) · [Record](data/wilson_window_fine.json)

Further results use [binary observations after hiding the shift](WILSON_ALIGNMENT_MATCH.md), [a quarter-period cap](WILSON_ALIGNMENT_TRACE.md), [differences of log kernel expectations](WILSON_ALIGNMENT_GAIN.md) and [one-axis displacement tests](WILSON_ALIGNMENT_BOUND.md).

## 1. What suffices

Use the same isotropic periodic $SU(2)$ Wilson measure, actual coefficients, positive transfer, ordered hierarchy and bounded local detector (3) of [the window argument](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows). Write $m$ for the selected physical mass. Use $P$ for the physical period, $D$ for ticks per unit and $L=PD$. For the positive spectrum in Perron units let $E_i$ be the physical energies, $\ell_i\in(\mathbb Z/L)^3$ their spatial momentum labels, and
$$
 z_v(s)=\sum_{i:\ell_i=v} e^{-sE_i},\qquad
 p_j=\frac{e^{-PE_j}}{\sum_i e^{-PE_i}},\qquad
 w_l=\sum_{j:\ell_j=l}p_j .
$$
Fix $\alpha>0$, $0<\delta\le1$, $s\sim\alpha\log P$ in physical units with $sD$ positive and even, and any principal label $|v|_\infty=o(P)$. It can be $(1,0,0)$. Take a set $\mathcal M$ of exact labels, which may depend on the pair. Suppose on arbitrarily large retained periods with arbitrarily late full meshes there that
$$
 \boxed{\begin{gathered}
    \log(1+z_v(s))\le P^{1-\delta+o(1)},\\
    \sum_{l\in\mathcal M}w_l=1-o(1),\qquad
    \log|\mathcal M|\le P^{1-\delta+o(1)}.
 \end{gathered}}                                                      \tag{1}
$$
Then
$$
                         \boxed{m\ge3\delta/\alpha .}                 \tag{2}
$$

Only **one absolute fine label** enters the first line of (1). The second line permits exponentially many labels anywhere in the fine momentum group. It imposes no energy cutoff or bound on the number of states within a label. It follows, for instance, from the same bound on the Shannon entropy of $(w_l)$ by discarding information contents above $(1+\operatorname{Ent}(w))\log P$. A [shorter argument in §7](#7-only-a-share-of-the-detected-signal-is-needed) allows this localization hypothesis to hold for only part of the detected signal. It also gives a test using one positive integral. [Section 8](#8-a-test-on-the-ordinary-cube-that-needs-no-detector-data) uses only a comparison of two ordinary opposite slices to supply that integral. The ordered limits forbid bounding $\log L$ by a function of $P$.

For example at $\delta=1/2$, the two logarithms in (1) may grow as $P^{1/2+o(1)}$ while giving $m\ge3/(2\alpha)$. For zero momentum one can allow more labels by [using an energy quantile instead](WILSON_WINDOW_QUANTILE.md#7-an-alternative-that-counts-occupied-momentum-labels). For nonzero $v$ the present proof strengthens [the fixed-number argument](WILSON_WINDOW_QUANTILE.md#8-one-prescribed-exact-fine-label-including-a-nonzero-label). The [absolute class argument](WILSON_WINDOW_SECTOR.md) avoids any label hypothesis at the cost of including aliases. None of these upper estimates has been established for the required Wilson trajectory.

## 2. A detector with finite momentum range and exponentially small spatial tails

Suppose $m<a_0<b<3\delta/\alpha$. Choose the detector $G$ of the window proof with fixed width $w$, fixed support and, say, eight normalized unit physical differences in each spatial coordinate. These orders are **independent** of the moment order below. Write $Q_t$ for the time-$t$ transfer and $Z=\operatorname{Tr}Q_P$. Choose
$$
           1-\delta<\kappa<1-\alpha b/3,\qquad n=\lfloor P^\kappa\rfloor .
$$
We will use even orders $r$ with $2n\le r\le C_0n$ for a large fixed constant $C_0$. In particular $r=o(P)$, $\log P=o(r)$ and the two logarithms in (1) are $o(r)$.

On the one-dimensional fine translation grid in physical units use the probability proportional to
$$
         f_P(h)=\left|P^{-1}\sum_{j=0}^{P-1}
                         e^{2\pi i jh/P}\right|^{2P}.                 \tag{3}
$$
Use the product measure on the three axes and average the translates of $G$ with it, obtaining $\widetilde G$. The probability is nonnegative, has frequencies of principal magnitude at most $P(P-1)$ in each coordinate, and has mass outside $|h|_\infty\le1$ at most $C e^{-cP}$. Indeed for $1\le |h|\le P/2$ the magnitude before exponentiation is at most $1/(2|h|)$ by the sine quotient. For $|h|\le c'/\sqrt P$ it is at least $1-C/P$ by centering the sum and using the cosine bound. The sum of the weights is thus at least $c''D/\sqrt P$ at late meshes. On $\epsilon\le |h|\le1$ with any fixed $\epsilon>0$, the magnitude is bounded away from one by uniform convergence to the absolute sinc function there. This proves concentration at zero.

The one-tick modulus gives $\|\widetilde G-G\|_\infty=o(1)$, hence the same reflected norm error. The spectral projection onto $0<E_i-E_j<a_0$ is contractive in that norm, so the positive lower bound of the detector persists. The reading $G^{\rm loc}$ obtained by omitting the shifts beyond one unit, without renormalizing, has the same differences on a bounded base, fixed enlarged support, and $\|\widetilde G-G^{\rm loc}\|_\infty\le C e^{-cP}$. We use $\widetilde G$ for the exact spectral support and $G^{\rm loc}$ for spatial estimates.

For any $r$ translates of $\widetilde G$ in the same window, the product insertion $F$ has
$$
       F_{ij}=0\quad\text{unless}\quad
             |\ell_i-\ell_j|_{\infty,{\rm circ}}\le rP(P-1).          \tag{4}
$$
Here simultaneous spatial translation of the **reading** has Fourier support in the sum of $r$ frequency boxes, and passage to the insertion kernel is linear and intertwines translations. No factorization of same-time insertion operators is used. Thus sources from $\mathcal M$ can reach at most $|\mathcal M|(2rP^2+1)^3$ fine labels. The logarithm of this number is $o(r)$, uniformly through arbitrarily fine meshes.

## 3. Getting a large even moment after discarding exceptional labels

Let $\Omega$ be a fixed-spacing grid in a middle quarter of the spatial cube as in [the independent-window estimate](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows), with spacing $H$ chosen sufficiently large for the enlarged support. Define
$$
 X=|\Omega|^{-1}\sum_{x\in\Omega}
            \widetilde G_x(A)\widetilde G_x(A')
$$
for the two reflected windows. At a fixed even physical delay $t_0$ their ordinary pairing obeys $\mathbb E X\ge c_0e^{-a_0t_0}=:d_0$, by the positive band and translation invariance. Choose $0<c_0<1$ independent of $t_0$. Put $\xi=d_0/32$ and take $t_0$ sufficiently large that $\xi>4e^{-bt_0}$. Fix it for the rest of the proof.

Let $S=\{j:\ell_j\in\mathcal M\}$. Restrict the exterior kernel to these source indices in the **unshifted** two-window integral, keeping the ordinary normalization. Denote the resulting functional by $\Lambda_S$. Its difference from ordinary expectation has total variation mass at most $\sqrt{1-\pi(S)}=o(1)$ by the half-ring proof of [the marginal bound (9)](WILSON_WINDOW_QUANTILE.md#4-a-finite-estimate-for-the-signed-window-measure) at zero shift. This restriction can have either sign. Nevertheless
$$
 \Lambda_S(X^r)=\mathbb A_{\mathbf x}
    \sum_{i,j:\,j\in S}p_j e^{2wE_j}
       |(F_{\mathbf x})_{ij}|^2 e^{-t_0(E_i-E_j)}\ge0,                \tag{5}
$$
where $F_{\mathbf x}$ is the product insertion of $r$ translated readings and $\mathbb A$ averages all ordered $r$-tuples, allowing repetitions.

The next argument uses a binomial polynomial as in [the transfer report §9](wilson_swarm/results/transfer-20261231T203936460774Z.md). Set $q=\lceil n/(8\xi^2)\rceil$ and
$$
               p_n(x)=\Pr\{\operatorname{Binomial}(q,x^2)\ge n\}.
$$
On $[-1,1]$ it is bounded between zero and one. The ordinary probability of $X\ge d_0/2$ is at least $d_0/2$ by the mean and $X\le1$. In this region $q X^2\ge32 n$, so $p_n(X)\to1$ uniformly by the variance bound for the binomial law. Thus $\Lambda_S(p_n(X))\ge d_0/4$ eventually. If all even moments of orders $2n$ through $2q$ were at most $\xi^r$ at their respective orders $r$, (5) and expansion would give
$$
 |\Lambda_S(p_n(X))|
   \le\sum_{j=n}^q\binom qj \xi^{2j}(1+\xi^2)^{q-j}
   \le e^{q\xi^2}\left(\frac{e q\xi^2}{n}\right)^n=o(1).
$$
For the second inequality bound the two factors separately by $e^{q\xi^2}$ and $\sum_{j\ge n}(q\xi^2)^j/j!\le(e q\xi^2/n)^n$ using the exponential generating function with tilt $n/(q\xi^2)>1$. Therefore at each successful pair some even $r\in[2n,2q]$ has $\Lambda_S(X^r)>\xi^r$. The cutoff $q$ is less than a fixed multiple of $n$.

## 4. Moving the signal to the prescribed label

For this $r$ write $C^*(h,t)$ and $A_l^*(t)$ as in [the absolute Fourier comparison](WILSON_WINDOW_QUANTILE.md#8-one-prescribed-exact-fine-label-including-a-nonzero-label), with the new smoothed product. Explicitly, $C^*$ sums (5) over all sources at delay $t$ with factor $\exp(2\pi i\ell_i\cdot h/P)$, and $A_l^*$ keeps the terminal label $l$. The real-space shifted integral of $X^r$ is nonnegative since $r$ is even. Thus $A_0^*(t)\ge A_l^*(t)\ge0$. Equations (4)–(5) imply
$$
       A_0^*(t_0)\ge\frac{\xi^r}{|\mathcal M|(2rP^2+1)^3}
                         \ge(\xi/2)^r                               \tag{6}
$$
eventually. The remaining issue is to move from zero to $v$ without a factor depending on $D$.

**Far displacements.** For every fixed $B>0$ there exists $R_B<\infty$ such that, uniformly for $2n\le r\le2q$ even and $|h|_{\infty,{\rm circ}}\ge R_B$,
$$
                          |C^*(h,t_0)|\le e^{-Br} .                 \tag{7}
$$
Here the coefficients implicit in the fixed-degree estimate (5) of the window proof would be uncontrolled as $r$ increases. We give a separate count.

Replace the smoothed detector by $G^{\rm loc}$ in the shifted integral. The cost is at most $2r C e^{-cP}$ since the positive shifted law has mass at most one. For the localized product, use the diagonal Hilbert–Schmidt square in [the proof of (5)](WILSON_WINDOW_QUANTILE.md#3-keeping-the-relative-zero-signal-after-dropping-rare-sources), absorbing the source phase into the Cauchy–Schwarz test. Its bound on the squared modulus averages ordinary products of $4r$ localized marks. In a maximizing spatial coordinate there are $2r$ independent base positions on the grid, each accompanied by a translated partner at offset $h$.

Fix a large distance $R$, independent of $P$, and take $|h|_\infty>2R$ in periodic distance. Call a base index isolated if no other entry in the entire projected list is within $R$ of it. If fewer than $r$ are isolated, at least $r$ have a neighbor belonging to a different base index. Choose $r$ such indices and point each to a neighbor's base index, recording whether that neighbor is shifted. Delete one arrow per directed cycle. There are at least $r/2$ remaining arrows since every cycle has length at least two. For $a$ remaining arrows there are at most $2^{2r}(4r)^a$ possible forests, by specifying the vertices with an outgoing arrow, their parents and the shift choices. Given the parent, each child has probability at most $C_H(1+R)/P$ of satisfying its constraint by the grid count. Sum out leaves. The exceptional probability is at most
$$
       2^{2r}\sum_{a=\lceil r/2\rceil}^r
                       (4r C_H(1+R)/P)^a .
$$
For fixed $R$ this is smaller than $e^{-Ar}$ for any fixed $A$ eventually since $q=o(P)$.

On the other tuples move $r$ isolated marks independently in that axial transfer. For precision the projected lists occupy two intervals of length at most $P/4$. Cut the circle in a complementary gap of length at least $P/4$. In the resulting lift each list is on a grid of spacing $H$. Group the second grid with the first by its common nearest offset in $[-H/2,H/2]$, extending the first grid in both directions for this purpose. Centers in different groups are at least $H/2$ apart. Each occupied group fits in a strip of common width less than $.55H$ using large $H$. The strip centers can be placed at the midpoints of the two grid positions, whether or not both positions are occupied. Distinct strip centers are at least $H$ apart including the seam. A mark isolated by $R\gg H$ is alone in its strip with both neighboring gaps at least $R-O(H)$.

Use a common even Schatten exponent giving extended strip width in $[.60H,.70H]$ with all lengths converted to ticks as in §2 of the window proof. Integer strip endpoints fit with slack. Keep two normalized differences in each moving mark. The mixed analytic bound on discs of radius $R/10$ is one after normalization. All displacements use at most a small fraction of each original gap, and the other marks are bounded even when rows coincide. Mixed Cauchy estimates and integration over the unit difference steps give $(C/R^2)^r$, with $C$ independent of $r,R$ and of the cutoff. Choose $R$ large depending on $B$, then take the tails in $P,D$. The exceptional count, square root and $O(r e^{-cP})$ cost give (7) with $R_B=3R$.

Choose $B$ so $e^{-B}<\xi/8$. At $|h|_\infty<R_B$ the Fourier cosine for $v$ is at least $1/2$ eventually because $|v|_\infty=o(P)$. The estimate (7) bounds the entire outer average in modulus. By positivity and (6),
$$
          A_v^*(t_0)\ge \tfrac12 A_0^*(t_0)-\tfrac32 e^{-Br}
                        \ge \tfrac14(\xi/2)^r .
$$
The part with $E_i-E_j\ge rb$ costs at most $e^{-rbt_0}$ since $A_v^*(0)\le1$. Recall $\xi>4e^{-bt_0}$. All remaining weights at delay $t=s/2\ge t_0$ are at least their old weights times $e^{-rb(t-t_0)}$. Therefore
$$
                    A_v^*(s/2)\ge \tfrac18(\xi/2)^r e^{-rbs/2}.       \tag{8}
$$
Only fixed local detector data were extracted. The growing products, spatial averages and varying delays were handled by finite inequalities.

## 5. The independent-window upper estimate

Let $\nu_v$ be the complex two-window measure with absolute projection $v$ on the facing gap $s/2$ and ordinary exterior of length $P-2w-s/2$. It has variation mass at most one by averaging nonnegative shifted kernels. For any event $E$ of independent probability $p$, the [last estimate of the fixed-number proof](WILSON_WINDOW_QUANTILE.md#8-one-prescribed-exact-fine-label-including-a-nonzero-label) gives
$$
                |\nu_v|(E)\le 2p^{1/16}+2\sqrt{z_v(s)}\,p^{1/8}.
$$
It concerns the measure alone and has no dependence on the number of insertions. Let $X_{\rm loc}$ use the localized detector. Apply the independent concentration estimate (4) of that proof to the **single** fixed-order detector $G^{\rm loc}$. The constants are uniform since its support, sup bound and difference orders are fixed. With $R_0=1+\log(1+z_v(s))$ this yields
$$
 |\nu_v|(|X_{\rm loc}|\ge x)
     \le \min(1,C\exp(R_0-cP x^{2/3})).
$$
For even $r$ in our range, integration above and below $cP x^{2/3}=2(R_0+\log(1+C))$ gives
$$
 \int |X_{\rm loc}|^r d|\nu_v|
         \le \left[\frac{C'(R_0+r)}P\right]^{3r/2}.
$$
Indeed the upper tail after substitution costs at most $(2/(cP))^{3r/2}(3r/2)!$. Thus
$$
   A_v^*(s/2)\le
            \left[\frac{C'(R_0+r)}P\right]^{3r/2}+2r C e^{-c'P}.       \tag{9}
$$
Under (1), $R_0=o(n)$ and $r\asymp n$. The last term of (9) is negligible relative to (8) since $r\log P=o(P)$. Taking logarithms and dividing by $r\log P$ in (8)–(9) requires $\alpha b\ge3(1-\kappa)$, contrary to the choice of $\kappa$. This proves (2).

## 6. A single information quantity and what is still missing

A sufficient way to combine the two tests is to require
$$
 \log(1+z_v(s))+\operatorname{Ent}(w)\le P^{1-\delta+o(1)}.             \tag{10}
$$
This implies (1) and can be stronger because rare labels can dominate Shannon entropy. The second term uses **only the distribution of total thermal momentum**. It is the entropy of the Fourier coefficients of the normalized spatially shifted partition function at the full period $P$. It need not control the entropy of all eigenstates or the short-clock trace. An alternative independent of the Perron value replaces $z_v(s)$ in this test by the raw ratio $Z_v(s)^2/Z_v(2s)$, which dominates it for a nonempty sector.

The test deliberately separates the number of populated thermal labels from the number of states in a single label. A finite lattice provides only the bound $\operatorname{Ent}(w)\le3\log(PD)$ without using dynamics. This can diverge in the very first limit. Neither the required entropy estimate nor the upper bound on one absolute fine sector has been established for the actual Wilson family. The proof is conditional on the detector, the hierarchy and the displayed tests.

## 7. Only a share of the detected signal is needed

For a detector $G$ as in §2 with insertion $B$, put
$$
 u_l=\sum_{\substack{i,j:\ell_j=l\\0<E_i-E_j<a_0}}
             p_j e^{2wE_j}|B_{ij}|^2,\qquad \rho=\frac{P}{1+|v|_\infty}.
$$
These weights sum to at most one by the unshifted reflected norm bound. The detector guarantees a positive lower bound on their sum. In (1) replace $\sum_{\mathcal M}w_l=1-o(1)$ by the weaker requirement
$$
          \boxed{\displaystyle\sum_{l\in\mathcal M}u_l\ge c_P,
          \qquad 0<c_P\le1,\qquad \log(1/c_P)=o(\log\rho).}           \tag{11}
$$
The two logarithmic upper bounds of (1) are still needed on the same witnesses. For every fixed $a_0>m$ required in the contradiction one can choose the detector, the sets and the cofinal witnesses afresh. All local detector data are uniform on those witnesses. The original hypothesis implies (11) with $c_P$ constant because the omitted band weight is at most $\sqrt{\pi(S^c)}$ by positivity of the spectral terms and the half-ring bound at delay zero. A fixed positive share of the signal suffices. For fixed $v$ one may even take $c_P=1/\log P$. Nothing about the distribution of the remaining signal is required.

Here is a shorter proof for this case and for (1). It replaces the smoothing, polynomial approximation and label counting of §§2–4 through (6). Use the original local $G$ throughout, with $X$ and $\Lambda_S$ as in §3 and a single even order $r=2\lfloor P^\kappa\rfloor$. Keep $m<a_0<b<3\delta/\alpha$ and $1-\delta<\kappa<1-\alpha b/3$ as before.

**Band and delay.** Take an even physical delay $t_0=O(1+\log(1/c_P))$ sufficiently large that
$$
        d_0=c_P e^{-a_0t_0},\qquad \xi=d_0/32>4e^{-bt_0}.
$$
This is possible since $b>a_0$. In particular $t_0=o(\log\rho)$, $t_0<s/2$ eventually and $\xi^{-1}=\rho^{o(1)}$. We have $\Lambda_S X\ge d_0$ by (5) at order one and $\|\Lambda_S\|_{\rm TV}\le1$ by the half-ring bound. Thus $|\Lambda_S|(|X|\ge d_0/2)\ge d_0/2$.

**Exterior zero projection.** Let $\lambda$ be the positive measure with the exterior restricted to label zero and the facing gap unrestricted, with the original normalization $1/Z$. Its mass is $z_0(P)/Z$. For $e=P-2w-t_0$, the exterior kernels obey $|K_{e,l}|\le K_{e,0}$ by Fourier averaging nonnegative kernels. The restriction $S$ comprises $N=|\mathcal M|$ **complete** labels, so $|\Lambda_S|\le N\lambda$. This does not hold by the same reasoning for arbitrary subsets of states in those labels. In particular
$$
                  \lambda(|X|\ge d_0/2)\ge \frac{d_0}{2N}.           \tag{12}
$$
This is where the small list of labels is used.

**From the exterior to the facing gap.** In $\lambda$ the exterior kernel is invariant under spatial translations on either endpoint separately. A shift $h$ in the facing kernel may therefore be put entirely on the second window by a change of variables. Write $X_h$ for the resulting reading. By the one-tick bound and telescoping, $\|X_h-X\|_\infty\le C|h|_\infty$ in physical units. For $|h|_\infty\le c d_0$ we have $|X_h|\ge d_0/4$ on the event of (12). The fraction of such shifts is at least $c'(d_0/P)^3$, uniformly even for small $d_0$, by counting grid points including the origin. Every other shift contributes a nonnegative integral since $r$ is even. Averaging projects the facing gap to zero. Removing the exterior restriction afterwards adds only nonnegative spectral terms by the reflected square. Therefore
$$
    A_0^*(t_0)\ \ge\ L^{-3}\sum_h\int X_h^r\,d\lambda
          \ \ge\ c'(d_0/P)^3\frac{d_0}{2N}(d_0/4)^r
          \ \ge\ (\xi/2)^r .                                      \tag{13}
$$
Indeed $\log N+\log P+\log(1/d_0)=o(r)$. The two projections here have distinct roles.

**Uniformity when the signal shrinks.** Use §4 after (6) directly with local $G$. For a variable $\xi$ take $R=C_1\xi^{-2}$ for a large fixed $C_1$. Then $R=\rho^{o(1)}=o(\rho)$ and $r(1+R)/P=P^{\kappa-1+o(1)}$. The exceptional forest probability, even after its square root, is $\exp(-\Omega(r\log P))$. The ordinary bound for the remaining tuples after taking the square root is $(C/R)^r$, at most $(\xi/32)^r$ by increasing $C_1$. There is no smoothing error. Thus (7) holds beyond $3R$ with right side $(\xi/16)^r$ and the cosine on the inner region is at least $1/2$. Equations (8) and (9) follow with the new $\xi$, omitting the smoothing error. Because $\log(1/\xi)=o(\log P)$, the normalized logarithmic comparison is unchanged. This proves (2) under (11).

One may also start directly at (12). With the same choices of scales and detector, it suffices that
$$
      -\log\lambda(|X|\ge d_0/2)\le P^{1-\delta+o(1)}                \tag{14}
$$
on the witnesses for the single-sector trace upper bound. This version only asks about a **positive integral**. It uses the ordinary partition as denominator, so a small total mass of $\lambda$ is included in its cost. The estimate (14) is not known for Wilson. Neither is the upper bound at one exact fine label.

## 8. A test on the ordinary cube that needs no detector data

Only the second input of §7 is at issue here. One can state a sufficient condition without specifying the detector, any label list or the Perron value. Observe two complete opposite time slices $x,y$ of the original cube. Compare their ordinary joint density $f$ to the density $\bar f$ after translating the second slice by a fresh uniformly random fine spatial shift. Put
$$
      k(x,y)=Q_{P/2}(x,y),\qquad f(x,y)=k(x,y)^2/Z,\qquad
      \bar F(x,y)=L^{-3}\sum_h F(x,U_h y).
$$
The bar on $F$ denotes a spatial average. In general $\bar f\ne \bar k^2/Z$. Write $I(x,y)=\log(f/\bar f)$ for the log likelihood ratio. It suffices, on the same witnesses as the sector upper bound, to have
$$
        \boxed{\Pr_f(I>B_P)=o(1),\qquad 0\le B_P\le P^{1-\delta+o(1)}.}       \tag{15}
$$
For this criterion return to a fixed detector band weight and a sufficiently large **fixed** $t_0$ as in §3. Neither (11) nor a bound on the total number of occupied labels is needed.

**Proof.** Put both windows, including their facing gap, into the first half of the ring. Denote the ordinary law of that half with its endpoints by $\mu_*$. Take the unmarked exterior half and average its closing kernel over translations. The resulting positive measure on the first half is $d\lambda_*=(\bar k/k)\,d\mu_*$. On the windows it gives exactly $\lambda$ from §7 by commutation with the free transfer. The finite Wilson kernels are strictly positive. For every event $E$ in the first half and $G_B=\{I\le B\}$,
$$
 \begin{aligned}
 \mu_*(E\cap G_B)^2
     &\le \lambda_*(E)\int_{G_B} f\,\frac{k}{\bar k}\,dx\,dy\\
     &\le \lambda_*(E)e^B\int \bar f\,\frac{k}{\bar k}\,dx\,dy
       =\lambda_*(E)e^B .
 \end{aligned}                                                        \tag{16}
$$
The first step is Cauchy–Schwarz. For the equality, $\bar f/\bar k$ is invariant under shifting $y$, so $k$ can be averaged to $\bar k$. Thus $\lambda_*(E)\ge e^{-B}(\mu_*(E)-\Pr_f(I>B))_+^2$ without assuming independence between $E$ and the endpoints.

The ordinary band signal gives $\mu_*(|X|\ge d_0/2)\ge d_0/2$ with $d_0>0$ fixed. Under (15), the integral in (14) is at least $e^{-B_P}d_0^2/16$ eventually. This proves (14).

**How strong is the test?** There are two useful comparisons. First, $D(f\|\bar f)=\mathbb E_f I$ is the mutual information of a uniform unknown shift and the observed pair after applying it. This follows by writing the conditional density at each shift and changing variables. A bound $D(f\|\bar f)\le P^{1-\delta+o(1)}$ suffices for (15), since $\mathbb E_f(-I)_+\le\mathbb E_f e^{-I}=1$ and we can take $B_P=(1+D(f\|\bar f))\log P$. This is information about the relative translation only. By averaging under the integral,
$$
  D(f\|\mu_x\otimes\mu_y)=D(f\|\bar f)+D(\bar f\|\mu_x\otimes\mu_y)
$$
for the translation-invariant ordinary slice marginals $\mu_x,\mu_y$. The first term alone is tested here. Compare [complete opposite-cut information](WILSON_ANTIPODAL_INFORMATION.md).

Second, for any $N$ complete labels $\mathcal M$ write $k_{\mathcal M}$ for their projection of the half kernel. Finite Fourier Parseval at each $x,y$ gives $|k_{\mathcal M}|^2\le N\overline{k^2}$. On $\{I>B\}$ this implies $|k_{\mathcal M}|/k\le\sqrt{N e^{-B}}$. Orthogonality in the Hilbert–Schmidt norm gives the exact finite estimate
$$
   \left(1-\sqrt{Ne^{-B}}\right)_+^2\Pr_f(I>B)
       \le Z^{-1}\|k-k_{\mathcal M}\|_2^2
       =1-\sum_{l\in\mathcal M} w_l .                              \tag{17}
$$
Thus the list assumption in (1) proves (15) by taking $B=\log(4N)$. The proof of (15) from (1) and the direct use of (16) for fixed $v$ give a second way around the filtering and polynomial steps. The partial-signal condition (11) can still be used separately. Neither (15) nor the single-sector upper bound has been established on the Wilson trajectory. The elementary bound $I\le 3\log(PD)$ depends on the refinement and cannot supply (15).

**Consequence for a putative gapless limit.** Fix $v=(1,0,0)$ and $s\sim\alpha\log P$. Under the detector and hierarchy assumptions, if $m=0$ and $0<\delta<1$, then there is an $\epsilon_\delta>0$ such that on the ordered tails
$$
       \log(1+z_v(s))> P^{1-\delta}
       \quad\text{or}\quad
       \Pr_f\{I>P^{1-\delta}\}\ge\epsilon_\delta .                  \tag{18}
$$
Indeed fix $0<a_0<b<3\delta/\alpha$ and the positive constant $d_0$ of the fixed-delay argument. If both alternatives failed cofinally with $\epsilon_\delta=d_0/4$, (16) would imply (14) on those witnesses, contradicting $m=0$. This identifies an explicit obstruction. A gapless limit with a small sector trace would retain a fixed probability of a very large likelihood ratio for the correct spatial alignment of opposite slices. It does not assert which alternative occurs.

## 9. Verification scope

~~~sh
python3 -B -W error scripts/check_wilson_window_fine.py | diff -u data/wilson_window_fine.json -
~~~

The replay tests spatial filters, binomial identities, the forest count, Fourier comparison, exponents, the two projections in §7 and the likelihood estimates in §8 on finite examples.

The [Lean file](UnifiedTheory/Audit/WilsonWindowFine.lean) checks five deductions. They cover the finite label count in §4, the Fourier cosine comparison, subtraction of two error terms, the choice of exponents and the final ordered implication. In that implication the pairs are enumerated on the retained witnesses, $L$ in the code denotes $\log P$, and $y$ is $\log A_v^*(s/2)/r$ for the same order on both sides. The two log estimates are explicit premises. In §7 with shrinking signal, take a slightly larger $b$ in the lower estimate than the one used in (8), absorbing $\log(1/\xi)=o(s)$ into the difference. The formal verification does not cover the analytic bounds, detector, continuum construction or physical hypotheses.
