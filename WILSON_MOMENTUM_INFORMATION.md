# How much of the Wilson pin information needs spatial alignment?

[One-link disclosure, §§10–12](WILSON_LINK_REVEAL.md#10-a-direct-bound-on-the-purity-shortfall) · [Companion shift comparison GBR1249](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) · [Consecutive shifts GBR1233](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_variation.md) · [Purity threshold](WILSON_PURITY_ANGLE.md)

A uniform random displacement of the opposite pin can remove its precise registration while paying a controlled amount for **all** conditional links together. The bound below uses actual thermal momentum labels. It applies to the ordinary ring and also to conditioning on a successful slab test, with only one total relative entropy penalty. It leaves the mutual information carried by the displaced pin open, including all translation-invariant signals.

## 1. Finite estimate

Use the ordinary periodic isotropic $SU(2)$ Wilson measure $P_0$ on a spatial cube of $n$ ticks and a time ring of $2s$ ticks. Write $X,Y$ for the opposite spatial cuts. Take a private independent shift $g$ uniform in $\{0,\ldots,M-1\}^3$, $1\le M\le n$, and supply $\bar Y=\tau_gY$ in place of $Y$. The shift is **not** supplied. Use the same shifted pin for every link. The marginal law of either cut is invariant under translations.

Let $P$ be the physical transfer in Perron units, $z(t)=\operatorname{Tr}P^t$. Write $\lambda_i$ and $p_i\in(\mathbb Z/n)^3$ for the eigenvalues and integer translation labels in a common orthonormal basis, with repetitions. Use the distribution
$$
         \nu_i=\lambda_i^{2s}/z(2s),\qquad
         D_M(x)=\left|M^{-1}\sum_{l=0}^{M-1}e^{2\pi i l x}\right|^2 .
$$
Define a probability on $(\mathbb Z/M)^3$ by
$$
 \beta_k=\sum_i \nu_i\prod_{a=1}^3
              D_M(p_{ia}/n-k_a/M),\qquad
 B_M=-\sum_k\beta_k\log\beta_k .                                   \tag{1}
$$
All entropies are in nats. Then
$$
  0\le I_{P_0}(X;Y)-I_{P_0}(X;\bar Y)
          = I_{P_0}(g;X,\bar Y)\le B_M .                            \tag{2}
$$
At $M=n$ the budget $B_M$ is the entropy of the thermal momentum alone. For smaller $M$ it measures how much frequency variation remains over the displacement window.

Now condition $P_0$ on **any** event of probability $p>0$ to give $G_0$. Keep the shift independent, and put $\kappa_X=D(G_{0,XY}\Vert P_{0,XY})\le-\log p$. Use the original one-link degree, polynomial entropy fit and error tolerance $\zeta$ of [the conditional moment estimate](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs). The link count in that degree formula is $3n^3$, independent of our shift width $M$. Compute $F_d^{\rm blur}$ exactly as $F_d$ there, replacing $Y$ by $\bar Y$ in the conditional moments and averaging under the shifted $G_0$ experiment. Then
$$
 \boxed{\displaystyle
   I_{G_0}(X;Y)\le
     F_d^{\rm blur}+\kappa_X+\zeta+
                  \frac{B_M+\sqrt{2(1-p)B_M}}p .}                   \tag{3}
$$
The event need not be translation invariant. For the two restricted slabs the right side of (3) can replace $F_d+\kappa+\zeta$ in the sufficient threshold (20) of the disclosure note. For the unrestricted experiment take $p=1$. The extra budget has no factor for the number of links.

At $n=4s=2^j n_0$ with $n_0$ fixed, under the compact pressure assumptions in §4, we prove
$$
      \lim_{\delta\downarrow0}\limsup_{j\to\infty}
                   \sup_{1\le M\le\delta n}B_M=0 .                  \tag{4}
$$
Thus at any one fixed physical spatial side with those assumptions, a sufficiently small **fixed positive physical** uncertainty in the pin position can be afforded at arbitrarily small added cost, uniformly along refinement, provided $p$ is bounded below. No uniformity in growing physical side is asserted.

## 2. Fourier entropy on the actual Wilson ring

Use Haar coordinates on both cuts, equivalently the symmetric physical transfer before changing to the stationary probability space. Its kernel is nonnegative, real and symmetric, invariant under simultaneous translations. The joint density of $(X,Y)$ is the pointwise square of
$$
                    \psi(x,y)=P^s(x,y)/\sqrt{z(2s)} .
$$
This follows by gluing the two halves. Write $o=(x,y)$ and $\psi_g(o)=\psi(x,\tau_{-g}y)$. The observation $O=(X,\bar Y)$ has density $\bar p(o)=M^{-3}\sum_g\psi_g(o)^2$. Under the original law the posterior of $g$ given $o$ has probabilities $|a_o(g)|^2$ for the unit vector
$$
                  a_o(g)=M^{-3/2}\psi_g(o)/\sqrt{\bar p(o)} .
$$
Ignore points of zero marginal density. Take the unitary finite Fourier transform over the **index box** regarded as $(\mathbb Z/M)^3$. Then
$$
             \mathbb E_{\bar p}|\widehat a_o(k)|^2=\beta_k .
$$
Indeed the spectral expansion of $\psi$ has orthonormal terms $\varphi_i(x)\overline{\varphi_i(y)}$ in the two-cut space with coefficients $\sqrt{\nu_i}$. Translation of the second argument contributes the phase at $p_i$. Parseval and orthogonality give exactly (1), without assuming that $M$ divides $n$.

For clarity, for any unit vector $a$ and unitary Fourier transform $U$ on $N$ indices,
$$
 H(|a|^2)+H(|Ua|^2)\ge\log N .
$$
To see this, put $b=Ua$ and replace each nonzero entry of $a$ by its phase times $|a_i|^{1+z}$, and each nonzero entry of the row $b^*$ by its phase times $|b_j|^{1+z}$. Zero entries stay zero. Pair the new row and column across $U$ to get $f(z)$. On $\Re z=0$ the modulus is at most one by unitarity, and on $\Re z=1$ at most $N^{-1/2}$ by the matrix entries and the two unit $\ell^1$ norms. Apply the bounded strip maximum principle to $N^{z/2}f(z)$. At zero its value is one, so the real part of its right derivative is nonpositive. The derivative is $(\log N-H(|a|^2)-H(|b|^2))/2$, as required.

Apply this at each $o$ and use entropy concavity on the Fourier probabilities to obtain $I(g;O)\le B_M$. The shift is independent of $X$ and, under $P_0$, of $\bar Y$. Given the shift the experiment is invertible. The chain rule gives (2).

There is a direct bound for the *individual changes* in the ordinary predictive distributions. For any fixed order of the links $U_j$ of $X$ with prefixes $r_j$, (2) says
$$
 \sum_j\mathbb E D\!\left(
   \mathcal L(U_j\mid r_j,Y)\ \Vert\
   \mathcal L(U_j\mid r_j,\bar Y)\right)\le B_M,                    \tag{5}
$$
where both predictions use the same realized prefix. Indeed the sum equals $I(X;Y\mid\bar Y)$ by the independent channel. In particular twice the sum of expected squared total variations is at most $B_M$.

For a prescribed displacement $g$ there is an exact companion identity. In the two pinned experiments with opposite cuts $y,\tau_g y$, the average full-cut affinity is
$$
       \int \psi(x,y)\psi(x,\tau_g y)\,dx\,dy
        =\sum_i \nu_i\cos(2\pi p_i\cdot g/n).
$$
The marginal factors cancel by translation invariance. Consequently the expected symmetrized sum of the charged link losses up to the overlap stop of [§11](WILSON_LINK_REVEAL.md#11-stop-when-the-pins-are-distinguishable) is at most twice one minus twice this characteristic function. This follows from the fixed-pair stopped bound before averaging. Here the two pins are translates of the same sample, so this estimate does not address independent pins directly.

## 3. The single acceptance penalty

Extend both laws by the private shift, put $O=(X,\bar Y)$, and let $w$ be the uniform shift law. Set
$$
        r=\frac{dP_{0,gO}}{d(w\otimes P_{0,O})},\qquad
        J=I_{P_0}(g;O)\le B_M .
$$
The log is bounded at fixed cutoff by strict positivity and compactness. By independence before displacement and invertibility given $g$,
$$
 I_{G_0}(X;Y)-I_{G_0}(X;\bar Y)
    =I_{G_0}(g;O)-I_{G_0}(g;\bar Y)\le I_{G_0}(g;O).
$$
Changing the reference distribution in the latter entropy gives exactly
$$
 I_{G_0}(g;O)=D(G_{0,gO}\Vert P_{0,gO})
         -D(G_{0,O}\Vert P_{0,O})+\mathbb E_{G_0}\log r .          \tag{6}
$$
Let $E$ denote acceptance. Since $(\log^- r)^2\le2(r^{-1}-1+\log r)$, by the exponential series on $r<1$,
$$
 p\,\mathbb E_{G_0}\log r
      =J-\mathbb E_{P_0}\mathbf1_{E^c}\log r
      \le J+\sqrt{2(1-p)J}.
$$
This uses $\mathbb E_{P_0}r^{-1}=1$ on $g,O$.

For the blurred conditional fit, the unrestricted one-link laws are still mixtures of Wilson heat baths, since the shift acts only on the opposite cut. Thus the log approximation and relative entropy argument for (19) in the disclosure note apply to every prefix in this experiment. Keep the actual pinned fit error bound in that proof and discard the nonnegative unpinned error. This yields
$$
 I_{G_0}(X;\bar Y)\le F_d^{\rm blur}+\zeta+
           D(G_{0,O}\Vert P_{0,O})-D(G_{0,\bar Y}\Vert P_{0,\bar Y}).
$$
The first divergence cancels with the negative term of (6). The remaining positive divergence in (6) is exactly $\kappa_X$, by the invertible change $(X,Y,g)\mapsto (X,\tau_gY,g)$ with a common independent shift. This proves (3).

For the two identical restricted slabs one can use the stronger [cut information bound](WILSON_CUT_INFORMATION.md)
$$
           \kappa_X\le -\log(1-2\epsilon^2)
$$
when $\|G_s-P^s\|_2/\|P^s\|_2\le\epsilon<1/\sqrt2$ in Hilbert–Schmidt norm. Indeed the pointwise kernel ratio $u=G_s/P^s$ lies in $[0,1]$ and under $P_{0,XY}$ we have $p=\mathbb E u^2$, $\mathbb E(1-u)^2\le\epsilon^2$. The inequality $u^2\log u^2\le 3u^2-4u+1$ follows by differentiating the difference, whose derivative is $4(u-1-u\log u)\le0$. Consequently
$$
 \kappa_X=p^{-1}\mathbb E u^2\log u^2-\log p
     \le 1-\frac{1-2\epsilon^2}{p}-\log p
     \le-\log(1-2\epsilon^2).
$$
For the extra term in (3) one still needs a lower bound on $p$, for instance $(1-\epsilon)^2$.

## 4. Tightness of actual momentum labels on a dyadic refinement

Let $n=4s=2^j n_0$, with $n_0$ a fixed positive integer. The bare coupling may vary with $j$. Assume the following for ordinary rectangular Wilson tori at each common coupling, with the ordinary bulk subtraction proportional to volume.

* For every compact subset of $(0,\infty)^2$, assume $\log[Z(t,x,n,n)/Z(n,n,n,n)]$ is bounded in absolute value for the integer lengths $(t/n,x/n)$ in it, eventually, with a constant depending on the compact set.
* Assume $R=z(s)/\sqrt{z(2s)}$ is bounded along this sequence.

For instance uniform absolute log bounds on the bulk-subtracted sums on each of those compact sets suffice, since $R=Z(s,n,n,n)/\sqrt{Z(2s,n,n,n)}$ by cancellation of all exponential-in-time factors. We use arbitrarily small **fixed** ratios in the first assumption. We do not require a polynomial short-clock rate.

Use centered representatives of $p_i$ and let
$$
            a_K=\sup\{\nu_i:\ |p_i|_\infty>K\},
            \qquad \sup\emptyset=0 .
$$
We claim
$$
                  \lim_{K\to\infty}\limsup_{j\to\infty}a_K=0 .      \tag{7}
$$
This excludes escape of an individual thermally significant mode even if its fine momentum is $o(n)$ and oscillates through irrational physical shifts. Merely excluding a nonzero limiting fraction of the Nyquist momentum would not suffice.

Use first the longer time $n$, writing $\mu_i=\lambda_i^n/z(n)$ and
$$
              F(a)=\sum_i\mu_i\exp(2\pi i p_{i1}a/n)
$$
on the first axis, and similarly on the others. For each fixed $m\ge4$ and **every sufficiently large even divisor** $d$ of $n$, put $h=n/d$. The comparison needed is
$$
          |F((m+1)h)-F(mh)|\le C/m+C_m/d .                        \tag{8}
$$
Here $C$ is independent of $m$ and $C_m$ may depend on its fixed compact pressure data. All statements are eventual in $j$ at fixed $m$.

For clarity, combine the unrestricted integer clocks of [GBR1249, §1](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_unit.md) with the varying stride of [GBR1235](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_variation.md). The first comparison changes the time, spatial width and longitudinal shift by
$$
           (r x-a,x,a)\longmapsto(x-a/r,r x-2a,a/r),
           \qquad r=\ell/q,\quad 2q\mid x,\quad\ell\mid a
$$
for fixed coprime positive $\ell,q$. It costs $O_{r}(a/n)$ in absolute change of the shifted partition divided by the ordinary rectangular one, for $x\asymp n$ and $a/n$ sufficiently small. In fact the diagonal clocks $x/(2q)$ and $x/(2q)-a/\ell$ are integers. The diagonal reference power sums at the rounded half and three-halves clocks are bounded by compact-ratio ordinary sums by bracketing the other diagonal period by multiples of the reference clock. This gives the trace derivative bound of GBR1249 throughout the intervening clocks. The argument only requires a sufficiently small fixed $a/n$ at each ratio, so constants and thresholds are uniform over the allowed $d$. The ordinary axial clock adjustments at fixed width cost $O(|\Delta t|/n)$ for lengths between $n/2$ and $2n$ by the positive transfer argument of GBR1233. Both estimates use the same bulk subtraction at every step.

Choose nonnegative $i,k$ with
$$
              d/2=(m+1)^2 i +m(m+1)+m^2 k .
$$
Take $i<m^2$ in the required residue modulo $m^2$, then $k\ge0$ for large $d$. No transverse skew is present, so no parity of the number of crossings is needed. Starting at width $n$ run $i$ crossings of ratio one with shift $(m+1)h$, then one of ratio $(m+1)/m$, then $k$ of ratio one at shift $mh$. Just before the exceptional step the width is
$$
        x=n-2ih(m+1)=2hm[(m+1)i+(m+1)+mk].
$$
This supplies $2m\mid x$, and $m+1$ divides the shift. All other widths are even, including the one immediately following this crossing. The final width is $(m+1)x/m-2h(m+1)-2khm=n$. Since $i+k\le d/(2m^2)$, each length stays between $n/2$ and $2n$ for large $d$ and $m\ge4$. The ratio-one errors sum to $O(1/m)$. Their entry and exit clocks agree at each individual step and differ by twice the current shift between steps of a run. The two joins at the exceptional step and the endpoint clock adjustments together cost $O(1/m)$ because $|r-1|=1/m$ and $(m+1)/d\le1/m$ eventually. The single exceptional crossing costs $O_m(1/d)$. This proves (8) without a divisibility requirement on $h$.

For fixed $Q\ge4$ the variation of $F(lh)$ on $|l|<Q$ is therefore at most $C\log(2Q)+C_Q/d$, using trivial bounds on the first few steps. Center the nonnegative Fejér kernel with height $Q$ at $\theta=p_{i1}/d$ modulo one for an individual state. Its expectation under $\mu$ at the arguments $p_{j1}/d$ gives, if $\|\theta\|_{\mathbb R/\mathbb Z}>0$,
$$
 \mu_i Q
 \le\sum_{|l|<Q}(1-|l|/Q)F(lh)e^{-2\pi i l\theta}
 \le\frac{C\log(2Q)+C_Q/d}{\|\theta\|_{\mathbb R/\mathbb Z}} .
$$
The last estimate follows by summation by parts, since the triangular factor adds variation at most two.

Take an axis attaining $r_i=|p_i|_\infty>K$. If $4r_i\le2^j$, choose $d$ to be the smallest power of two at least $4r_i$. Then $d\mid n$ and $r_i/d\in[1/8,1/4]$. Otherwise choose $d=n$, so $r_i/d\in[1/(4n_0),1/2]$. In either case $d\ge2r_i$ and the phase distance is bounded away from zero. At fixed $Q$, all the comparisons thus apply for $K$ and $j$ sufficiently large. Sending $K$ to infinity after the mesh limsup, and then $Q$ to infinity, rules out any individual mass bounded below. Since $\nu_i\le\sqrt{\mu_i}$ by $z(n/2)^2\ge z(n)$, this proves (7). The second assumption of this section is needed to control the sum of the many small probabilities below.

## 5. Uniform information cost of a physical displacement window

The following bound is finite, with no pressure assumption. For any $K$ with $\eta=KM/n\le1/2$,
$$
 B_M\le4\log\!\left\{[1+6(\pi\eta)^{3/2}]^3+
                                 343R\,a_K^{1/4}\right\}.         \tag{9}
$$
Indeed, if $|p|M/n\le\eta$ and $q\ge1$ is the cyclic distance of the bin $k$ from zero modulo $M$, then
$$
              D_M(p/n-k/M)\le(\pi\eta/q)^2 .
$$
The numerator in the sine ratio is at most $\pi\eta$, and the denominator is at least $2(q-\eta)\ge q$. For an arbitrary $p$ instead center at the nearest bin to $Mp/n$ and use numerator at most one, obtaining $q^{-2}$ away from this bin. In either case use one at the central bin. There are at most two bins at each positive distance, and $\sum_{q\ge1}q^{-3/2}\le3$. Thus the sum of the $3/4$ powers of the first common envelope is at most $1+6(\pi\eta)^{3/2}$, and for each arbitrary label it is at most seven.

On the states with $|p_i|_\infty\le K$ use the product of the common envelopes to dominate their entire contribution to $\beta$. On the remaining states apply subadditivity of the $3/4$ power and use
$$
        \sum_{|p_i|_\infty>K}\nu_i^{3/4}
                   \le a_K^{1/4}\sum_i\sqrt{\nu_i}
                   =a_K^{1/4}R .
$$
Jensen's inequality $H(\beta)\le4\log\sum_k\beta_k^{3/4}$ gives (9). First choose $K$ large by (7), then take $\delta$ small for this fixed $K$. This proves (4). Also the total high-label probability is at most $R\sqrt{a_K}$. Hence the stopped loss for the prescribed shifts in §2 goes to zero uniformly over $|g|_\infty=o(n)$ under the same assumptions, by bounding the low-label phases by $6\pi K|g|_\infty/n$.

The argument controls only the part of conditional prediction that requires precise spatial alignment. Even an exactly translation-invariant random variable on each cut survives every displacement in the experiment. Neither (7) nor (9) bounds its correlation across time. A small upper bound on the remaining fitted information in (3) is still needed for the Wilson mass-gap application.
