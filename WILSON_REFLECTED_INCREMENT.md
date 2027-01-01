# A single Wilson information increment without a clock penalty

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Local pressure estimate](WILSON_LOCAL_PRESSURE.md) · [Earlier clock estimate](WILSON_FIXED_CLOCK.md) · [Slab records](WILSON_INCREMENT_DYNAMICS.md) · [Signal upper bound](WILSON_BAND_UPPER.md) · [Information upper bound](WILSON_RECORD_UPPER.md)

The key choice is to take a difference of **paired** readings, moving the two readings apart. Under the comparison law in the conditional relative entropy, reflection turns that motion into translation of one entire product. This lets us use ordinary chessboard estimates without a concentration hypothesis on a conditioned Wilson measure.

## 1. Statement

Use the ordinary four-dimensional isotropic $SU(2)$ Wilson cube with $s=PD\in4\mathbb N$ ticks per side. In this note $P,q$ are integers, $D$ is the number of ticks per physical unit and physical integer clocks are on the mesh. A time step used for insertions can be rounded to even ticks. Use the one-reference bound and the diagonal transfer and analytic interpolation inputs of [the local pressure estimate, §2](WILSON_LOCAL_PRESSURE.md). No thermodynamic pressure limit is needed here. For the complete spatial cuts $X_i$ put
$$
 j_{P,D}(q)=P^{-3}I(X_0;X_{qD}\mid X_{(q+1)D}),\qquad
 j_P(q)=\limsup_D j_{P,D}(q).
$$
Use the positive finite measure $\nu_F$ of [D256](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md) for any real $|F|\le1$ supported at positive times through $w$ in a spatial box of radius $w\ge1$. This includes readings varying with the mesh, clock and reference. Write $\nu_F$ at finite mesh before taking limits.

For every $0<u<v$, $w$ fixed, and $N>0$ there is a constant independent of $P,q$ such that for all large $P$ and $1\le q\le P/8$,
$$
 \boxed{\displaystyle
 \limsup_D\sup_F \nu_F([u,v])
       \le C_{u,w,N}\, e^{qv}\big(\sqrt{j_P(q)}+P^{-N}\big).}       \tag{1}
$$
In particular at fixed $q$ and then infinite volume a weight of at least $\gamma$ forces $j(q)\ge c_{u,w}\gamma^2 e^{-2qv}$ for $j(q)=\limsup_P j_P(q)$. This removes the factor $q^{-8}\log^{-6}(2q)$ in the [earlier lower bound](WILSON_FIXED_CLOCK.md). At $q=\lceil a\log P\rceil$ choose $N>av$. The same exponential rate survives this joint limit.

There is a second version with $w=w_0q$ and energies of order $1/q$. Take the volume limit at each clock, then increase $q$. For $w_0\ge1$ fixed,
$$
 \boxed{\displaystyle
 \left(\limsup_P\limsup_D\sup_F\nu_F([u/q,v/q])\right)^2
                         \le C_{w_0,u,v}\,q^4 j(q).}                \tag{2}
$$
The statements are conditional analytic estimates. They put a lower bound on information needed to sustain such signals. The [period comparison](WILSON_RECORD_UPPER.md) gives an upper bound with a measurable subtraction. Establishing a sufficient rate remains open. The [direct spectral estimate](WILSON_BAND_UPPER.md) forces the variance fraction in (2) to vanish for supports of side $o(q)$, leaving open the scale proportional to $q$.

## 2. Changing the law of the paired readings

Choose an even integer $k\ge4$ and an integer step $\sigma\ge1$, writing $\sigma_D$ for the step on the even tick grid in physical units. Take $l=q+\lceil w+2k\sigma+3\rceil$ with $l<P/4$. Put $C=(X_{lD-s/2},X_{lD})$. At each spatial center $i$ form the two lists
$$
 A_{ia}=\tau_{-a\sigma_D}\theta F_i,\qquad
 B_{ia}=\tau_{q+a\sigma_D}F_i,\qquad 0\le a\le k ,
$$
where $F_i$ is the spatial translate, and $\theta$ reflects at zero. The left list lies between the earlier conditioning cut and zero. The right list lies between $q$ and $l$. All insertions are strictly inside the same half of the ring bounded by $C$.

Let $\mathbb P$ be the joint law of $C,A,B$ and $\mathbb Q$ its comparison law with $C$ unchanged and $A,B$ drawn independently given $C$, each with its true conditional marginal. Conditional on $C$, the two lists factor through the cuts at zero and $q$. Therefore by [D253](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md)
$$
  D_{\rm KL}(\mathbb P\|\mathbb Q)=I(A;B\mid C)
                  \le (l-q)P^3 j_{P,D}(q).                       \tag{3}
$$
Write $H_i=2^{-k}\sum_{a=0}^k(-1)^a\binom{k}{a}A_{ia}B_{ia}$, so $|H_i|\le1$. Translation invariance and the positive measure representation give
$$
 x_D=\mathbb E_{\mathbb P} H_i
   = \int e^{-qE}\left(\frac{1-e^{-2\sigma_D E}}{2}\right)^k d\nu_F(E)
   \ge0 .                                                        \tag{4}
$$
Evenness of $k$ deals with signed differences outside the desired band.

Under $\mathbb Q$ the whole array has another representation. On a single ordinary Wilson cube retain the left list and reflect the right list at $l$, using $\theta_l$. Given the two boundary cuts, the halves are independent, and reflection fixing the cuts interchanges their bridge laws. The resulting array including the cuts has law $\mathbb Q$. The link reversal is part of this reflection and the marks are real. Since $\theta_l\tau_a=\tau_{-a}\theta_l$, the resulting scores under the **ordinary** cube are
$$
 H_i^*=2^{-k}(1-\tau_{-\sigma_D})^k
            [(\theta F_i)(\theta_l\tau_q F_i)].                  \tag{5}
$$
This whole-product difference has zero mean. A bound on the second moment of a single score would not suffice for (3). We control exponential moments of a spatial sum.

## 3. Separated time rows in a spatial column

Set $d_0=A_k(1+w+\sigma)$ with a sufficiently large constant. Let $R=2^J$ and choose $m=2R\lceil P/(2Rd_0)\rceil$. With a fixed large power of two $K_1$ specified below take
$$
 L=2K_1\lfloor s/(2K_1m)\rfloor .
$$
Require $P\gg R d_0$ and $(R d_0)^4/P\le1$. Use the same $M=(m/2)^3$ spatial centers, subset $S$, maximum distances and radii $r_i\le R$ as in [the local pressure proof, §3](WILSON_LOCAL_PRESSURE.md). We show
$$
 \limsup_D\left|\mathbb E\prod_{i\in S} H_i^*\right|
 \le\prod_{i\in S} C_k r_i^{-\beta_k},\qquad
                    \beta_k=k(31/32)^3>3 .                        \tag{6}
$$
It is essential that $d_0$ can be fixed when the time between the two factors in (5) tends to infinity.

**Spatial subdivision.** Use only the three spatial reflections until a singleton column has been isolated. The column seminorm for spatial side $rL$ uses spatial repetition $(m/r)^3$ on the rectangle of spatial sides $mL$ and time side $s$, with root $1/(m/r)^3$. Allow an arbitrary bounded function of the entire temporal column. Positivity, the product estimate and triangle inequality follow by the same three row applications as in (3) of the local pressure proof. Refinement of a parent gives eight children, each repeated $(m/r)^3$ times. The trimming cost on the initial three axes is $\exp(o_D(1))$ as before. A good center is at least $rL/64$ from its spatial walls. At $r\ge64$ the fraction of good choices of spatial origin is at least $(31/32)^3$.

**Time at a singleton.** Fix a good column, put $H=rL$ in ticks and write $T=2l-q$ in physical units for the distance between the two unshifted center times in (5). Use the support fraction $\epsilon$ and disk fraction $\rho$ of the local pressure estimate and $K_0=128$. Choose $K_1$ dyadic with $K_1>8K_0/\epsilon$. Increase $A_k$ so $w+k\sigma_D$ fits well inside both the support and Cauchy margins even at side $L/K_1$. Use the following two cases.

* If $T\le\epsilon H/(2K_0 D)$ group both factors as one mark in a row of side $L'=H/K_0$. The support radius is at most $\epsilon L'/D$ around the first center, including rounding. Apply the order $k$ version of the Cauchy estimate (6) in the local pressure proof.
* Otherwise use two disjoint time rows of side $L'=H/K_1$. The center separation exceeds four such sides, and the complementary gap is ample since $T<P/2$. For $S_0=\tau_{-\sigma_D}$ and $\delta=1-S_0$ expand
$$
 \delta^k(fg)=\sum_{a=0}^k\binom{k}{a}
                  (\delta^a f)(S_0^a\delta^{k-a}g).
$$
Use the triangle inequality in the column seminorm. In each term the separate marks now have orders $a$ and $k-a$, with the extra translation included in the second mark.

For clarity, in both branches use D35 first in time with exponent $m'=mL/L'$. There are one or two occupied rows. Their free time after Hölder corresponds to clock $mL+O_{P,m,K_1}(1)$, so trimming in time costs $\exp(o_D(1))$. On each resulting cube of side $mL$, apply D35 on the three spatial axes with the same exponent. Choose the fractional center positions of the local pressure proof separately in the disjoint short intervals. Since good centers have separations at least $H/32$ in each distinct spatial coordinate, they fit. For each original time row there are $(m/r)^3$ spatial copies. The time Hölder root followed by three spatial roots gives power $1/(m')^4$ for each fully reflected short-cell pairing. The column root then gives one geometric mean of short-cell seminorms **per original time row**.

The exponential factor in (4) of the local pressure proof is at most $\exp(C(1+P^3)/(m')^4)=O(1)$ because $(R d_0)^4/P\le1$. For any order $0\le a\le k$ the norm of the corresponding difference is at most $C_k r^{-a}$ by Cauchy and integration, since $\sigma_D/(L'/D)=O(1/r)$. Thus each split product costs at most $C_k r^{-a}r^{-(k-a)}=C_k r^{-k}$, as does the grouped difference. Bad columns cost at most one. Geometrically average over the $R^3$ spatial origins and absorb $r<64$ into the constant. This proves (6). All extractions and sums over subsets take place at fixed $P$, even if the chosen $R$ depends on $P$.

## 4. Entropy and the limits

The graph sum of [the local pressure proof, §4](WILSON_LOCAL_PRESSURE.md) applies directly with exponent $\beta_k$. For example use a private sign per site with conditional mean $H_i^*$, then Jensen to pass from the signs to the actual scores. For $0<t\le t_k$,
$$
 \limsup_D\frac1M\log\mathbb E_{\mathbb Q}
                  \exp(t\textstyle\sum_i H_i)
                \le C_k(t^2+tR^{-\beta_k}) .
$$
Here the entire expectation under $\mathbb Q$ was first converted to an unconditional Wilson expectation by (5). There is no application of the exponential moment bound at a fixed value of $C$.

Apply the entropy variational inequality with (3). For $x=\limsup_D\sup_F x_D$ this gives
$$
 tx\le 8 d_0^3 (l-q) j_P(q)+C_k(t^2+t R^{-\beta_k}).
$$
Indeed $P^3/M\le8d_0^3$. Optimize at a small fixed multiple of $(x-C_kR^{-\beta_k})_+$, using $x\le1$. We obtain
$$
 x\le C'_k\left[d_0^{3/2}\sqrt{(l-q)j_P(q)}+R^{-\beta_k}\right].   \tag{7}
$$

* For (1) use $\sigma=1$ and take any even $k\ge4$ with $\beta_k>4N$. Let $R$ be the largest power of two at most $P^{1/4}/d_0$. All geometric hypotheses hold for sufficiently large $P$ uniformly for $q\le P/8$. On $[u,v]$ the multiplier in (4) is at least $e^{-qv}((1-e^{-u})/2)^k$ for fine meshes. In (7) both $l-q$ and $d_0$ are bounded independently of $q$.
* For (2) take $k=4$, $\sigma=q$, $w=w_0q$. Then $d_0=O_{w_0}(q)$ and $l-q=O_{w_0}(q)$. First take $P\to\infty$ at each fixed $q$ with the same rule for $R$. The lower multiplier is now at least $e^{-v}((1-e^{-u})/2)^4$. This proves (2).

Under the additional thermal trajectory and one-tick hypotheses of [the finite slab comparison, §§5–6](WILSON_INCREMENT_DYNAMICS.md), the same $j_P(q)$ in (1) and (2) can be computed with its three compressed records. Use sufficiently large clocks for the shorter trace in the one-tick estimate. At each fixed $P,q$ the hidden information and the clock error both tend to zero as the mesh is removed. The private channels on the three disjoint slabs are independent. The replacement is made in the **scalar bound** after the comparison with the full cuts, since reflecting a slab conditional on its finite record would not give independent halves.

Consequently on the field and density hypotheses of D257, $j(q)=O(e^{-2\mu q})$ would exclude all energies in $(0,\mu)$. So would such an upper bound on one unbounded subsequence of integer clocks, for a common field limit. A family of spectral weights going to zero on bands $[u/q,v/q]$ alone would not justify this inference. The required upper rate for the actual retained Wilson records is still unknown.

## 5. In an ergodic field limit a single quantile suffices

This version uses three cuts at $0,q,2q$ and **an additional field hypothesis**. Write $Y_a=X_{aD}$ and let
$$
 I_q=i(Y_0;Y_q\mid Y_{2q})
   =\log\frac{d\mathbb P_{Y_0,Y_q\mid Y_{2q}}}
                  {d(\mathbb P_{Y_0\mid Y_{2q}}\otimes\mathbb P_{Y_q\mid Y_{2q}})}
                        (Y_0,Y_q).
$$
The lower-case $i$ denotes the random log likelihood evaluated on the actual path. In particular $I_q$ in this section is a **random variable** and can be negative. A density is only used before the field limit.

Suppose the bounded approximating readings of interest have a common translation-invariant Euclidean probability limit ergodic under spatial translations. More precisely, require the joint first and second moments of their paired scores and any finite list of fixed physical spatial translates to converge in the ordered limits, including rounded shifts, to those of this ergodic system. Require also that for every fixed clock the limiting reflected pairings of these readings are those of their vectors in the reconstructed space, and that their complex linear span is dense there. A dense class of bounded approximants with these properties suffices. These assumptions are stronger than convergence of the two-point functions alone.

On this extraction the following test suffices for $E_H((0,\mu))=0$. For an unbounded sequence of integers $q$, with $a_q>0$ and $\limsup (\log a_q)/q\le-2\mu$ along that sequence, require
$$
 \boxed{\displaystyle
 \limsup_{P\to\infty}\limsup_{D\to\infty}
           \mathbb P\{ I_q/P^3\le a_q\}>0
                     \quad\text{at each such fixed }q .}         \tag{8}
$$
For instance a median bound at this rate suffices. The positive probability in (8) can depend on $q$. All fixed-clock limits must be compatible with the stated field limit. The condition makes no estimate on the upper tail of $I_q$. It has not been verified for the Wilson trajectory.

**Proof.** Fix a bounded reading and take $k=4,\sigma=1,l=2q$ in §§2–3 at any sufficiently large fixed clock, so that both lists fit. Use $R$ growing with $P$ as in (1). Let $S$ be the average score over **all** spatial lattice translates. It is also the average, over all lattice origins, of the sparse averages $M^{-1}\sum_i H_i$. Use the same conditional comparison for these entire lists and include both intermediate cuts $Y_0,Y_q$ in the two lists. The conditional density ratio on this enlarged space is exactly
$$
 Z=i(Y_0;Y_q\mid C),\qquad C=(C_-,Y_{2q}),\quad C_-=X_{2qD-s/2},
$$
because the other readings are separate conditional channels given these cuts and $C$. Reflection still realizes the comparison law $\mathbb Q$ for the enlarged lists. Jensen and translation invariance transfer the exponential bound of §4 to $M S$, with no factor from counting origins.

Write $x(q)=\lim_P\lim_D\mathbb E_{\mathbb P} S$. Under $\mathbb P$, $S\to x(q)$ in probability. Indeed the whole-torus averaging operator is an $L^2$ contraction and is unchanged when preceded by any convex average of fixed spatial translations. In the limiting system finite convex combinations of translates of the score converge in $L^2$ to its mean. To see this, the element of least norm in the closed convex hull of translates is invariant by uniqueness, hence constant by ergodicity, and keeps the mean. Choose a finite combination with arbitrarily small variance and use the moment hypothesis for its finite-mesh counterpart. The variance of $S$ is at most that variance. This proves the assertion without a uniform mixing rate or ergodicity on any specified discrete sublattice.

If $x=x(q)>0$, choose $t$ a sufficiently small fixed multiple of $x$ in §4. At fixed $q$, $R^{-\beta_k}$ tends to zero. Since $M/P^3$ is bounded below by a positive constant depending only on the reading size and reference inputs, Chernoff gives, for $c_w>0$ independent of $q$ and large $P$,
$$
 \limsup_D \mathbb Q\{S\ge x/2\}
                 \le \exp(-4 c_w P^3 x^2).
$$
By change of measure, the actual probability of $S\ge x/2$ and $Z\le2c_w P^3 x^2$ is at most $\exp(2c_wP^3x^2)$ times the comparison probability. Furthermore the chain rule and conditional separation give
$$
     I_q= Z+i(C_-;Y_q\mid Y_{2q}).
$$
For any information density at the true law, the probability that it is below $-b$ is at most $e^{-b}$ by integrating the reverse likelihood. Consequently
$$
 \limsup_P\limsup_D
      \mathbb P\{I_q/P^3\le c_w x(q)^2\}=0
                 \qquad\text{if }x(q)>0.                          \tag{9}
$$
This is why a quantile can replace an expectation.

By (8)–(9), $x(q)\le\sqrt{a_q/c_w}$. On the other hand in the reconstructed space (4) gives
$$
 x(q)\ge e^{-qv}((1-e^{-2u})/2)^4
                \langle F,E_H([u,v])F\rangle
                \quad (0<u<v<\mu).
$$
Taking the indicated clocks to infinity forces that spectral projection to vanish on every approximating vector. Density proves the exclusion.

Under [the assumptions on the compressed records, §§5–6](WILSON_INCREMENT_DYNAMICS.md), (8) can equally be used with the random information density of their three values at $0,q,2q$. Indeed the $L^1$ discrepancy from the cut log likelihood tends to zero at each fixed sufficiently large $P,q$ by (8) there, now with $r=u=qD$. Enlarge the threshold from $a_q$ to $2a_q$ when passing back to the cuts. This leaves the rate unchanged. The same mass gap conclusion then follows, conditional on the field hypotheses of this section.

## 6. A direct Wilson integral for the quantile test

Here is a positive-integral version of (8) with an upper bound on its rate. Put $v=qD$, $K_j=K^j$ for the unmarked Wilson transfer in Perron units, $Y(j)=\log\operatorname{Tr}K_j$, and integrate against the three probability Haar references. For $t>0$ fixed set $\lambda=t/P^3$, using $P$ large enough that $2\lambda<1$. Define
$$
 \begin{split}
 M_{P,D}(t,q)= e^{-Y(s)}\int
   & K_v(x,y)K_v(y,z)K_{s-2v}(z,x)\\
   &{}\times \left[
      \frac{K_{2v}(x,z)K_{s-v}(y,z)}
           {K_v(x,y)K_s(z,z)}\right]^\lambda\, dx\,dy\,dz .
 \end{split}                                                       \tag{10}
$$
Any common per-tick scalar normalization cancels. Multiplication of the three bridge kernels gives the joint density. The bracket is precisely the inverse conditional likelihood. Thus $M_{P,D}=\mathbb E\exp(-t I_q/P^3)$ and $0<M_{P,D}\le1$ by Hölder. In the finite compressed version replace the integral by $\sum_{abc}p_{abc}^{1-\lambda}(p_{ac}p_{bc}/p_c)^\lambda$ over positive joint masses, using the three records.

Write $\overline M(t,q)=\limsup_P\limsup_D M_{P,D}(t,q)$. At each fixed clock put
$$
 a_*(q)=\inf\{a\ge0:\limsup_P\limsup_D
                       \mathbb P(I_q/P^3\le a)>0\}.
$$
For any fixed $t_0>0$ the spectral signal and one-period pressure bound this quantity from opposite sides, giving
$$
 c_w x(q)^2\ \le\ a_*(q)
       =\lim_{t\to\infty}\frac{-\log\overline M(t,q)}t
       \ \le\ \frac{-\log\overline M(t_0,q)}{t_0}
       \ \le\ 2q p_1(2q)\qquad(t_0>0).                            \tag{11}
$$
The first inequality needs the field assumptions of §5. The last uses the thermal extraction of the [pressure comparison](WILSON_PRESSURE_DYNAMICS.md).

For $a<a_*$ nonnegative, the low event in the definition has vanishing probability. Its contribution to the expectation also vanishes by Cauchy–Schwarz, since $M_{P,D}(2t,q)\le1$. Hence $\overline M(t,q)\le e^{-ta}$, also true at $a=0$. For $a>a_*$ its probability has positive ordered upper limit $p_a$, giving $\overline M(t,q)\ge p_a e^{-ta}$. Taking $t$ to infinity proves the identity and the middle inequality. The same argument applies to the compressed records, with the same $a_*$ by the vanishing log likelihood discrepancy in §5. This step needs no large-deviation principle or uniform speed of convergence.

For the final inequality Jensen gives $-\log M_{P,D}/t_0\le J(v,v)/P^3$. By the chain rule and translation invariance,
$$
 J(v,v)\le I(X_0;X_v)+J(s-2v,v).
$$
The first term is at most $(1+2v/(s-2v))Y(2v)$ by [D24](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/endpoints.md) and clock convexity. For the last term use [D251–252 and D258](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md). For $s\ge 32v$ set $m=s/4$ and $d_i=H_i-H_{i+1}$ in the notation there. Then
$$
 \begin{split}
 J(s-2v,v)&\le v J(m,1)=v(d_m-d_{s-1}),\\
 d_m&\le \frac{Y(\lfloor m/2\rfloor)+Y(s-m)}
                     {m-\lfloor m/2\rfloor}
       \le 16Y(2v)/s,\qquad
 -d_{s-1}\le 2Y(s/2)/s .
 \end{split}
$$
The two bounds on the decrements follow by averaging the decreasing decrements to the left of $m$, and by the last-tick estimate of D259, respectively. Thus the extra term costs at most $18(v/s)Y(2v)$. Dividing by $P^3$ and using $Y(2v)/P^3\to2q p_1(2q)$ proves (11).

For example a single sufficient test under §5 is that $\overline M(e^{2\mu q},q)$ stay bounded below by a fixed positive constant along unbounded integer clocks. The proven upper bound on $a_*$ from the rectangular pressure estimates is only $O(1/q)$. It gives no such lower bound on the integral for exponentially growing $t_0$.

One can see the limitation of the rate directly at the level of the spectral integral. Consider Lebesgue measure on $[0,1]$ with $k=4,\sigma=1$. Its support reaches arbitrarily small positive energies, yet
$$
 0<x(q)=\int_0^1 e^{-qE}\left(\frac{1-e^{-2E}}2\right)^4dE
       \le \int_0^\infty e^{-qE} E^4 dE=\frac{24}{q^5}.
$$
Thus an upper bound of order $1/q$ for the square of this score leaves room for a gapless spectrum. This checks the inference from the scalar inequalities alone. It makes no claim that this trial measure comes from Wilson fields.

## 7. Checks

The [finite program](scripts/wilson_local_pressure.py) checks the dyadic isolation, the connected-component expansion, the shifted product formula and a positive two-state transfer with a two-time reading. For that example it enumerates the two half bridges, checks the reflected law of the full list and the mean of the joint score against an independent signed-energy calculation. It also reconstructs the inverse likelihood in (10) from explicit three-cut marginals for four transfers, including a rank-one test. The [Lean module](UnifiedTheory/Audit/WilsonLocalPressure.lean) checks selected finite identities and inequalities from both notes. Neither check establishes analyticity, a continuum field limit, ergodicity or the rate in (8).
