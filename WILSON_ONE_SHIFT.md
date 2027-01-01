# Testing a physical mass with one spatial shift of the original Wilson cube

31 December 2026 (New York) · Conditional proof for review · [Neutral sector](WILSON_NEUTRAL_AUDIT.md) · [Chambers](WILSON_CONTINUUM_BRIDGE.md) · [Finite checks](scripts/check_wilson_one_shift.py) · [Record](data/wilson_one_shift.json) · [Lean](UnifiedTheory/Audit/WilsonOneShift.lean)

## 1. Result and quantifiers

Consider the isotropic four-dimensional $SU(2)$ Wilson reference cubes with the actual coefficient at each retained index pair. Use the [ordinary extraction, insertions, symmetries and cuts](WILSON_NEUTRAL_AUDIT.md#2-normalizations-and-inputs). The physical side is $P$, the number of ticks per unit is $D$, and $L=PD$ is even. In addition assume continuum covariance under rotations in each coordinate plane with continuous action on the separated tests and their reflected Gram matrices, or the ground-space condition in §4. For the physical conclusion use the selected reconstruction of §6. Take the mesh limit inside the period limit throughout.

Write $Q$ for the positive transfer in Perron units and $z=\operatorname{Tr}Q^L$. Choose $J=I$ or the **neutral** projection $J=2^{-3}\sum_g U_g$ averaging all eight electric center flips. These operators and the translations commute on the gauge-invariant slice since changing representatives of a center seam is a vertex gauge change there. For a spatial translation by $h$ ticks let $V_h$ be its unitary on the slice. Set
$$
 \begin{aligned}
 \chi_J(h)&=\frac{\operatorname{Tr}(J V_h Q^L)}{\operatorname{Tr}(J Q^L)},
 & b(h)&=\min(1,\|h\|_{\rm circ,\infty}/D),\\
 B_J(P,D)&=\min_{h\ne0}\frac{1-\chi_J(h)}{b(h)^2},
 & m_J&=\max\left(0,\limsup_P\limsup_D
               \frac{-\log B_J(P,D)}{P}\right).
 \end{aligned}                                                     \tag{1}
$$
Take the maximum of the three shortest absolute coordinate representatives for the circular norm. Zero is the identity of the finite translation group. Use $-\log 0=+\infty$. In fact $0<\chi_J\le1$ by kernel positivity and the trace bound. The neutral comparison is weaker since
$\operatorname{Tr}(JQ^L)/z\ge1/8$ and the discarded sectors contribute nonnegative real deficits, so $B_J\le 8B_I$.

**Theorem.** The ordinary reflected generator has no spectrum in $(0,m_J)$. In every selected theory satisfying §6 the physical mass is at least $m_J$. In particular one can use **any** nonzero shift on each successful cube, even one chosen after looking at the measure. It is enough that for some $m>0$, at arbitrarily large retained $P$ and then arbitrarily late retained $D$ there, one has
$$
                      1-\chi_J(h)\le b(h)^2 e^{-mP}.               \tag{2}
$$
The proof allows a multiple ground space before selection. No reference to excited-state counts or the gap of a finite transfer is required. The neutral test uses only eight unshifted and eight translated center-twisted closings (including the identity twist) of the same action and size. The version $J=I$ uses just two partitions.

**Consequence if the gap fails.** For every $\epsilon>0$, on all sufficiently large retained periods and then all sufficiently late retained meshes, *every* nonzero shift has
$$
                      1-\chi_J(h)> b(h)^2 e^{-\epsilon P}.          \tag{3}
$$
One tick gives a $D^{-2}$ factor. Shifts of at least one physical unit have no such factor. The same implication with $\epsilon$ larger than the selected mass holds for a positive finite mass. Equations (2) and (3) concern the actual dynamical law. This note proves neither behavior for it.

## 2. Making a displacement macroscopic

Let $a=\|h\|_{\rm circ,\infty}>0$. Choose $k=\lceil L/(4a)\rceil$, $H=kh$. Then
$$
       L/4\le ka\le L/2,\qquad k b(h)\le P/2,\qquad
       1-\chi_J(H)\le k^2(1-\chi_J(h)).                             \tag{4}
$$
For $k\ge2$, $(k-1)a<L/4$ gives the upper bound since $k\le2(k-1)$. For $k=1$ it follows directly. No coordinate wraps past half the period. The last comparison follows by summing $|u^k-1|^2\le k^2|u-1|^2$ in the simultaneous spectral list, $|u|=1$. Thus on the successful indices the new deficit $\delta$ is at most $(P/2)^2 e^{-mP}$. Using one coordinate signed permutation if necessary, a component of $H$ is between $L/4$ and $L/2$. Bounds below are uniform over the finite choices of that axis. Neither a common physical displacement nor a limit of $H/P$ is needed.

## 3. A signed-energy estimate with no gap hypothesis

Fix a positive-time combination $A$ of independently smeared local primary words. Take $F=A-\tau_{e_0}A$ and write $F$ also for its insertion in a slab of width $wD$ ticks, with $w$ a fixed integer and free physical margins at both ends. Thus $\sigma(F)=\sigma^0(F)=0$ by time translation. The free collars give $F=Q^a F'Q^a$ for some positive integer $a$, so null eigenvectors contribute nothing even at either endpoint. All terms commute with $J$ since one can put each center seam away from the support. Use the ordinary normalization even for $J\ne I$. Set $d=P-2w$ and write
$$
 C_J(t,h)=z^{-1}\operatorname{Tr}(JQ^{(d-t)D}F^*Q^{tD}V_h F V_h^{-1}).
$$
Let $C_+=C_I(0,0)$ and $C_-=C_I(d,0)$. Both are bounded on the ordered extraction. The latter is a reverse reflected pair on the same slab, by cyclicity.

In a joint eigenbasis of $Q,J,V_H$ use the positive list with eigenvalues $\lambda_i$, $j_i\in\{0,1\}$ and $u_i$ respectively. Put
$$
 \begin{gathered}
 p_i=\lambda_i^L/z,\quad W_i=|1-u_i|^2/2,\quad
 X_i^+=\lambda_i^{-2wD}(F^*F)_{ii},\quad
 X_i^-=\lambda_i^{-2wD}(FF^*)_{ii},\\
 A_\pm=\sum_i p_i j_i W_i X_i^\pm,\qquad
             \sum_i p_i j_i W_i=\delta\operatorname{Tr}(JQ^L)/z\le\delta .
 \end{gathered}
$$
For each **fixed** integer $\ell\ge2$ the quantities $M_\pm=\sum_i p_i(X_i^\pm)^\ell$ stay bounded. For $B=F^*F$ or $FF^*$ the bound is
$$
       M_\pm\le z^{-1}\operatorname{Tr}
           \left[Q^{L-\ell(2w+1)D}(Q^{D/2}B Q^{D/2})^\ell\right].
                                                                    \tag{5}
$$
Apply scalar Jensen in each eigenvector to the positive sandwiched operator. In the cyclic product each free gap is an integer number of ticks. This is an ordinary product of $2\ell$ independently integrated words. Margins separate all occurrences. The remaining long gap is the closing one, so all marks fit in a fixed compact box. Ordered convergence of separated tests bounds it. No uniformity as $\ell\to\infty$ is used. This is the [repeated-column argument](WILSON_THERMAL_HOLE.md#2-a-uniform-column-estimate-from-time-repetitions) with fixed smearing and fixed order.

For $R>0$ splitting at $X_i^\pm=R$ gives
$$
             A_\pm\le R\delta+2 R^{1-\ell} M_\pm .                 \tag{6}
$$
Fix $0<r<m$, choose $0<\alpha<m-r$ and an integer $\ell$ with $(\ell-1)\alpha>r$. With $R=e^{\alpha P}$, equations (4)–(6) imply $e^{rP} A_\pm\to0$ along the successful indices. Even just $\ell=2$ works for $r<m/2$.

For **all** $0\le t\le d$ on the physical grid the following finite bound holds
$$
\begin{aligned}
 0\le C_J(t,0)-\Re C_J(t,H)
 &\le 2e^{-rt} C_+ +2e^{-r(d-t)} C_-\\
 &\quad+2e^{r(d-t)}A_-+2e^{rt}A_+ .
\end{aligned}                                                       \tag{7}
$$
To verify it, index the row by $i$ and the column by $j$, retaining both in $J$. The weight at zero is $x=z^{-1}\lambda_j^{dD}|F_{ij}|^2$, the signed energy is $E=-D\log(\lambda_i/\lambda_j)$ and the weight at $t$ is $x e^{-tE}$. Write $y=x e^{-dE}$. The multiplier of this weight in the difference is $|u_i-u_j|^2/2\le2$. For $E\ge r$ use $2e^{-rt}x$ and for $E\le-r$ use $2e^{-r(d-t)}y$. In the remaining band the multiplier is at most $2W_i+2W_j$. Use $e^{r(d-t)}y$ for the row term and $e^{rt}x$ for the column term. Summing the nonnegative bounds gives (7). The negative energies here are thermal differences, so omitting them before the limit would be unjustified.

## 4. A distant correlation from fixed measurements

For every fixed integer $t\ge0$ we claim, without (2),
$$
      \limsup_P\limsup_D\
          \sup_{\|H\|_{\rm circ,\infty}\ge L/4}|C_J(t,H)|=0 .       \tag{8}
$$
The proof has two different uses of reflection. At finite volume use only axial cuts. In the limiting hierarchy use real rotations.

**Taking a spatial direction as the clock.** Choose an axis $b$ with a large displacement. The two marks $\Theta_0 F$ and $\tau_{t e_0+H/D}F$ can each be put in a slab of the same fixed integer width $v$ in direction $b$. Take the same origin relative to the local centers and fixed free margins. Write $d'=P-2v$. Both free gaps $s,d'-s$ in this new clock are at least $P/4-2v$. Either order of the marks is allowed.

For $J=I$ use the ordinary transfer in this direction. For the neutral $J$, pair the original temporal twists $g,g+e_b$ with $g_b=0$ as in [the transverse cut construction](WILSON_NEUTRAL_AUDIT.md#3-which-seams-can-be-avoided). The $0i$ signs for $i\ne b$ are time-independent spatial plaquette weights in this clock. The transfer $K_g$ is positive. Summing the two closing signs inserts $I+V$ for the commuting flip $V$ of the links crossing the original time seam. Both marks commute with $V$ because the seam is away from their supports. Choose cuts in each transverse coordinate outside the two projected support intervals, and the $b$ closing in a free gap. Such cuts exist even with the transverse displacement.

Take a common eigenbasis for $K_g,V$ on the positive list. With slab matrices $X,Y$ the expansion is a sum of terms $X_{ij}Y_{ji}$ with nonnegative weights proportional to $\kappa_j^{(d'-s)D}\kappa_i^{sD}$, where $\kappa_i$ are the eigenvalues. Both indices are restricted to $V=1$. All common normalizations are retained, including the ordinary denominator and the twist weights. For $J=I$ omit the projection. For a fixed integer $R>0$ and $R\le s\le d'-R$, each weight is at most the sum of its values at $R,d'-R$, by monotonicity of one exponential. Apply $2|X_{ij}Y_{ji}|\le |X_{ij}|^2+|Y_{ji}|^2$ and sum. Thus $|C_J(t,H)|$ is bounded by **half the sum of four reflected autocorrelations** in the $b$ clock at gap $R$. Each of the two marks contributes both its forward and reverse pair. Indeed swapping the two free gaps interchanges the two orientations, with the same sign restriction.

**Returning each short pair to a fixed location.** In these four quantities the two copies have identical transverse location. The widely translated occurrence can be recentered by translation of the whole pair, moving the seams with it. The resulting cuts can be moved to standard cuts outside the fixed box. Explicitly one moves the $i$ cut of a $0i$ twist by flipping the links through the $0$ cut in the intervening $i$ strip. To move the $0$ cut one flips links through the $i$ cuts in the intervening $0$ strip. The unchanged cut in either operation misses the marks. The $b$ cut sits in the exterior gap of each reflected product. One can cyclically place the $b$ closing there since the marks commute with the closing flip. The paired sum thus gives precisely the neutral functional on each new reflected pair. This recentering is only used **after** separating the two different marks.

All four products are now fixed compact separated tests for fixed $R$. In the neutral case the [fixed-word rotation estimate](WILSON_NEUTRAL_AUDIT.md#4-rotating-a-marked-twist-in-the-limit) rotates each twisted pair back to an original-time reflected pair with $o(1)$ error. Its neutral value is bounded above by the ordinary one there by dropping the commuting projection. Ordinary convergence and covariance return the ordinary bound in the $b$ clock. For $J=I$ use ordinary convergence directly. This step never rotates a word whose diameter is diverging.

**Killing the stationary contribution.** Each of the four continuum pairings takes the form $\langle G,T_b(R)G\rangle$ with $G$ a difference of transverse translates in direction $e_0$ by one unit, possibly with reversed sign, orientation or displacement. Here $T_b$ denotes the reflected semigroup in direction $b$. We give the reason why $\lim_{R\to\infty}T_b(R)G=0$ even when the ordinary ground space is multiple.

One sufficient ground-space condition is the upstream selection certificate [still](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Phase/Mixture.lean#L138) with the compatible quarter turns. It makes spatial translations act identically on the ordinary time-fixed space. A quarter turn taking $b$ to time identifies the two reflected spans isometrically and carries the transverse $e_0$ translation to a spatial one. Every $G$ above is thus orthogonal to the $b$ ground space.

Here is a separate argument using the stated continuous rotations instead of the ground-space condition. For fixed positive $b$-half words $B,C$ and a fixed real transverse displacement $u e_0$, rotate $R e_b+u e_0$ to $\sqrt{R^2+u^2}\,e_b$ by a rotation tending to the identity. In
$$
           S((\Theta_b B)\,\tau_{R e_b+u e_0} C)
$$
rotate the two local patterns separately about their own origins, using covariance for the whole configuration. The new first vector is obtained by reflecting the rotated $\Theta_b B$ back. Both resulting vectors tend in reflected norm to $B,C$ by fixed margins and continuity of the Gram matrices. Contractivity bounds the error independently of the large separation. The limit is $\langle B,\Pi_b C\rangle$, with $\Pi_b$ the ground projection of this clock, independent of $u$. On the other hand the original expression tends to $\langle B,\Pi_b U(u e_0) C\rangle$ by strong convergence. Hence $\Pi_b(U(u e_0)-I)=0$ by density. This proves the assertion for $G$. Take the ordered upper limits at fixed $R$ and only then let $R$ grow. There are finitely many choices of signs and axes. This proves (8).

## 5. Excluding an open energy interval

Apply (7) at fixed $t=2n$, $n\ge0$ integral. The [local neutral lower bound](WILSON_NEUTRAL_AUDIT.md#5-proof-of-the-fixed-distance-identity) applied to the word translated forward by $n$ gives
$$
                  C_I(2n,0)/8-o(1)\le C_J(2n,0)\le C_I(2n,0).
$$
Indeed both centered and uncentered versions agree for the time difference. This comparison is only needed at displacement **zero**. Along the cofinal successes (8) removes the distant term in (7), and (6) removes both weighted errors. Writing $T$ for one unit of ordinary continuum time and $v=[A]$, ordered convergence therefore gives
$$
   \langle (1-T)v,T^{2n}(1-T)v\rangle
                \le 16 e^{-2rn}\|(1-T)v\|^2 .                       \tag{9}
$$
For $J=I$ replace 16 by 2. Each fixed $n$ gives an inequality for the same limiting hierarchy. For instance, with only upper limits of absolute errors one can pick a retained $P$ from the success set past the outer tolerances for the finitely many tests, then an arbitrarily late successful mesh past their inner tolerances. In (8) first fix $R$ large for that tolerance. No simultaneous limit over all words or all delays is being assumed.

If the spectral measure of $v$ for $T$ charged any compact interval $[a,b]\subset(e^{-r},1)$, the left side would be at least its mass times $(1-b)^2a^{2n}$, impossible as $n$ grows. Separated smearing gives a total set by continuity and mollification. Let $r$ increase to $m$ and then take the supremum over the rates supplied by (1). This proves the ordinary assertion. After spectral exclusion the prefactor in (9) can be reduced to one by the spectral theorem.

## 6. Selection and scope

Use [the chamber comparison](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states) for the same retained hierarchy, its bounded slab placements, receiving characters, physical heat identities and the independent selected vacuum assertion there. The two spectral inclusions in that result carry the open interval through selection. In particular (9) needs no estimate for a projection at unselected energy zero. In the selected representation the unique vacuum gives $\mathbf1_{[0,m)}(H_{\rm phys})=|\Omega\rangle\langle\Omega|$ for every successful positive $m$. With the spectrum condition and Lorentz covariance this excludes all nonzero forward mass orbits below $m$. An alternative is to assume [the full-support and continuation hypotheses](WILSON_SELECTED_HOLE.md) and apply that argument to the ordinary open interval.

This is a conditional implication for a specified $SU(2)$ extraction. It does not verify all upstream hypotheses, identify an admissible continuum theory for every compact simple group or prove (2).

## 7. A fixed contraction on two cuts

There is a way to replace an exponentially small target in (2) with a **single ratio bounded away from one**, using a shorter time box at the same bare coefficient. Assume $4\mid P$ as on the reference schedule. Use just the shift $H=(L/2,0,0)$ and its even and odd projections $P_\pm=J(I\pm V_H)/2$. Define
$$
    a(s)=\operatorname{Tr}(P_+ Q^{2s}),\qquad
    b(s)=\operatorname{Tr}(P_- Q^{2s}),\qquad
    s_0=L/4,\quad s_1=L/2-D,\quad k=P/4.
$$
Here the argument $s$ is in ticks. $0\le b(s)\le a(s)$ by positivity of the translated kernel trace. If $b(s_1)=0$ the reference deficit vanishes. Otherwise define
$$
                  q=\frac{b(s_1+D)}{b(s_1)}
                      \frac{a(s_0)}{a(s_0+D)} .
$$
The two traces are log-convex separately, by Cauchy–Schwarz on their nonnegative spectral sums. Thus at each of the $k$ steps from $s_0$ to $L/2$ the odd ratio is at most its last value and the even ratio is at least its first value. Consequently
$$
  \frac{1-\chi_J(H)}{1+\chi_J(H)}
      =\frac{b(L/2)}{a(L/2)}
      \le q^k \frac{b(s_0)}{a(s_0)}\le q^k .                       \tag{10}
$$
The even comparison at the **first** step matters. There is no assumption of log-convexity of the quotient $b/a$. Set $q=0$ if the odd trace vanishes. A cofinal bound $q\le q_*<1$ implies a selected gap at least $-\frac14\log q_*$ for $0<q_*<1$ by (1). If the selected mass is zero then $\liminf_P\liminf_D q\ge1$. For instance $q\le 9/10$ would give a mass of at least $\log(10/9)/4$ in the physical units of this extraction. The number $9/10$ is an illustration, not a measured value.

### A positive-kernel test for the ratio

Let $g=P_+Q^{s_0}$ and $f=P_-Q^{s_1}$ denote kernels, and put $K=Q^D$. The kernel $g$ is strictly positive. One can form $f$ by propagating the odd projection under the positive transfer. Define probability densities on two and three cuts in product Haar measure by
$$
 \rho(u,y)=\frac{g(u,y)^2}{a(s_0)},\qquad
 \eta(u,x,y)=\frac{g(u,y) K(x,u)(Kg)(x,y)}{a(s_0+D)}.
$$
With $W(u,y)=f(u,y)/g(u,y)$ and $b(s_1)>0$ the identity is
$$
        q=\frac{\mathbb E_\eta|\mathbb E_\eta[W(U,Y)\mid X,Y]|^2}
                    {\mathbb E_\rho |W(U,Y)|^2}.                    \tag{11}
$$
Indeed the conditional mean is $(Kf)/(Kg)$ and the $(x,y)$ density is $(Kg)^2/a(s_0+D)$. Integrating the squares gives $b(s_1+D)/a(s_0+D)$ and $b(s_1)/a(s_0)$. By parity both means are zero. This version compares nonnegative squared norms, avoiding subtraction of complete partition values. It still requires control of the odd kernel, which can be very small.

The laws in (11) differ. Conditional Jensen alone does **not** give $q\le1$. For a counterexample let $R_c$ be the symmetric two-state Markov matrix with diagonal $(1+c)/2$ and off-diagonal $(1-c)/2$. Use $Q=R_{999/1000}\otimes R_{4/5}$, $J=I$, flip the first bit and take $P=16,D=1$. Both eigenvalues of each factor are positive, and the kernel is strictly positive. For $u=999/1000,v=4/5$ one has $a(s)=1+v^{2s}$ and $b(s)=u^{2s}a(s)$. The resulting $q$ exceeds $1.036$. The second bit affects the two time ratios differently even though the odds $b(s)/a(s)$ are completely independent of it.

## 8. One overlap with a weaker trace allowance

Use $f,K$ from §7, $f=f_+-f_-$ its positive and negative parts. When $b(s_1)>0$, let
$$
           \omega=\frac{\langle K f_+,K f_-\rangle_{\rm HS}}
                              {\|K f_+\|_{\rm HS}^2}.
$$
The two positive outputs have equal norm since translation by $H$ exchanges the parts and commutes with $K$. Hence $0<\omega<1$, using strict kernel positivity and $\|Kf\|>0$. Equivalently $\omega$ is the affinity of the two laws with densities proportional to $(K f_\pm)^2$ on the pair of cuts. By adding and subtracting the two outputs and using $\|K\|=1$,
$$
 \frac{b(s_1+D)}{b(s_1)}
  =\frac{\|Kf\|_{\rm HS}^2}{\|f\|_{\rm HS}^2}
  =\frac{1-\omega}{1+\omega}
       \frac{\|K|f|\|_{\rm HS}^2}{\|f\|_{\rm HS}^2}
  \le \frac{1-\omega}{1+\omega}.
$$
Only the odd trace needs to be propagated. With $\Delta=\log(a(s_0)/a(L/2))\ge0$ this gives
$$
             1-\chi_J(H)
                 \le 2\exp(\Delta)
                      \left(\frac{1-\omega}{1+\omega}\right)^{P/4}. \tag{12}
$$
In particular a cofinal $\omega\ge c>0$ together with $\Delta=o(P)$ gives a selected mass at least $\frac14\log((1+c)/(1-c))$. The count of even states at rest can be arbitrarily large. More generally the limsup of $\frac14\log((1+\omega)/(1-\omega))-\Delta/P$ in the order of (1) is a lower bound whenever positive. If the mass vanishes and $\Delta=o(P)$, the two positive laws must become perfectly distinguishable in the sense $\omega\to0$ and total variation tending to one. This follows from $\int\min(p,q)\le\int\sqrt{pq}$.

The overlap compares the two signs of a specified half-translation odd kernel after one physical unit. The roles of $\Delta$ and the normalization of the laws are explicit. No estimate here shows that the two images overlap uniformly or that the trace allowance holds along the physical trajectory.

## 9. Only curvature of the even trace is needed

There is a stronger bound which removes **any affine part** of the even log trace. It also tests whether the shape of the absolute value changes, even if the sign is almost perfectly preserved. Write $e=L/2$, $s=e-D$, $K=Q^D$, $f=P_-Q^s$, and take **any** integer $k\ge1$ with $e-kD>0$. Norms below are Hilbert–Schmidt norms, and $|f|$ denotes the pointwise absolute value of the kernel. For $b(s)>0$ put
$$
 \begin{aligned}
  \mathcal C&=\frac{\|K f\|^2}{\|f\|\,\|K^2 |f|\|},\\
  \Theta_k&=\log a(e-kD)+\log a(e+kD)-2\log a(e).
 \end{aligned}
$$
Then $0<\mathcal C\le (1-\omega)/(1+\omega)\le1$, $\Theta_k\ge0$ and
$$
 \boxed{\displaystyle
   \left(\frac{1-\chi_J(H)}{1+\chi_J(H)}\right)^2
                \le e^{\Theta_k}\mathcal C^{\,k+1}.}                \tag{13}
$$
In particular, for $k=P/4$, the three even time lengths are $L/2,L,3L/2$ in ticks. If $\Theta_k=o(P)$ and $\mathcal C\le c<1$ cofinally, the mass is at least $-\log(c)/8$ for $c>0$. In fact $e^{-\Theta_k/2}$ is the affinity of the two cut laws with densities $(P_+Q^{e\pm kD})^2/a(e\pm kD)$, with the squares taken pointwise. The integral of the product of the two nonnegative square roots is $a(e)/\sqrt{a(e-kD)a(e+kD)}$ by composition. Thus even overlap as small as $e^{-o(P)}$ suffices for this part. The curvature allowance here is independent of the size and linear slope of the even log trace. More generally a positive cofinal lower bound on $((k+1)\log(1/\mathcal C)-\Theta_k)/(2P)$ suffices.

**Proof.** With $r=b(e)/b(s)$, separate log-convexity and $b\le a$ give $b(e)\le a(e-kD) r^k$. Now $u_j=\|K^j|f|\|^2$ is itself log-convex by Cauchy–Schwarz. Its zeroth term is $b(s)$, so
$$
  \left(\frac{u_2}{u_0}\right)^{(k+1)/2}
       \le \frac{u_{k+1}}{u_0}
       \le \frac{a(e+kD)}{b(s)} .
$$
Indeed $|f|\le P_+ Q^s$ pointwise since $JQ^s$ and its translate have positive kernels. Applying the positive kernel $K^{k+1}$ gives the second inequality. Since $r=\mathcal C\sqrt{u_2/u_0}$, it follows that $b(e)r^k\le\mathcal C^{k+1}a(e+kD)$. Multiply by the previous upper bound on $b(e)$ and cancel $r^k>0$. This proves (13). If $b(s)=0$ the original deficit is zero and no ratio is required.

Moreover
$$
 \mathcal C=\frac{1-\omega}{1+\omega}
       \frac{\langle |f|,K^2 |f|\rangle}{\|f\|\ \|K^2|f|\|}.
$$
The second factor is a cosine. Thus a zero mass together with $\Theta_k=o(P)$ for $k=P/4$ forces both $\omega\to0$ and preservation of the normalized shape of $|f|$ under $K^2$. There is also a signed conclusion. Writing $c_0=\|K^2|f|\|/\|f\|$, positivity gives $\|K^2 f\|\le\|K^2|f|\|$, so
$$
 \max_{v=f,\,|f|}\frac{\|K^2 v-c_0 v\|^2}{c_0^2\|f\|^2}
     \le 2(1-\mathcal C).
$$
The common scale $c_0$ need not be close to one. All these implications concern the same retained limits as (3).

**A limit of the overlap approach.** Let $H$ act on four states by exchanging $1,2$ and $3,4$. Let $A$ be block diagonal with the first block the two-state uniform projection and the second the identity. Write $\phi=(\sqrt{(1-2p)/2},\sqrt{(1-2p)/2},\sqrt p,\sqrt p)$ for $0<p<1/2$ and $Q=uA+(1-u)\phi\phi^*$ with $u=e^{-m/D}$, $m>0$. Use $J=I$. This is a positive semidefinite transfer with strictly positive kernel and physical gap $m$. Its even trace is $1+u^{2s}$ and its odd trace $u^{2s}$. The odd kernel is supported on the last two states. Directly,
$$
             \omega=\frac{(1-e^{-2m})p}{e^{-2m}+(1-e^{-2m})p}.
$$
Thus $\omega\to0$ can coexist with a positive gap and vanishing trace curvature as $p\to0$ and $P\to\infty$. The loss of norm of $K|f|$ then matters. In this example the criterion (10) still has $q\to e^{-2m}$. The example has no Wilson spatial action.

## 10. A Wilson bound for paired bridges

The sign comparison admits an entirely positive endpoint experiment. Let $T=K^2$ and define laws on three cuts $(u,v,y)$ and on a midpoint $x$ respectively by
$$
 d\Xi_\pm=\frac{f_\pm(u,y)T(u,v)f_\pm(v,y)}{\|Kf_\pm\|^2}\,du\,dv\,dy,
 \qquad B_{uv}(x)=\frac{K(u,x)K(x,v)}{T(u,v)} .
$$
The two $y$ marginals agree since translation by $H$ of both $u,v$ interchanges the signs. The $x,y$ law after sampling the midpoint has density $(Kf_\pm)^2/\|Kf_\pm\|^2$. Therefore for **any** coupling $\pi$ of $\Xi_+,\Xi_-$ keeping $y$ the same,
$$
                \omega\ge \mathbb E_\pi \int\sqrt{B_{uv}B_{u'v'}}.    \tag{14}
$$
Use Cauchy–Schwarz inside each conditional coupling given $y$. As in [the two endpoint argument](WILSON_RADIAL_PERSISTENCE.md#2-one-change-of-endpoint-at-a-time), Jensen against $M=B_{uv'}$ or $B_{u'v}$ bounds the inner integral below by the exponential of minus half the lesser sum of the two relative entropies from $M$ to $B_{uv},B_{u'v'}$.

For a more elementary Wilson estimate, let $d_1$ be the sum of normalized matrix chord lengths on all spatial links minimized over a vertex gauge change of one slice. Denote the bare coefficient by $\beta$ and put $w=\beta(d_1(u,u')+d_1(v,v'))$. Then
$$
       \int\sqrt{B_{uv} B_{u'v'}}\ \ge\ \frac1{\cosh(w/2)}.         \tag{15}
$$
Indeed, lift both probabilities to the full path of length $2D$ with the specified endpoints. Use independent endpoint gauge changes, extended as identity on interior vertices. These preserve the midpoint marginal. The spatial endpoint actions are constants removed by normalization. Each altered endpoint link enters just one temporal face on the inward side. Its change in normalized real trace is at most its chord distance by unitary invariance and Cauchy–Schwarz. Thus the ratio of the unnormalized path densities, after dropping endpoint factors, lies in $[e^{-w},e^w]$. If its square root is $Z$, put $a=e^{-w/2}$ and $b=e^{w/2}$. The pointwise inequality $Z^2+1\le(a+b)Z$ gives
$\mathbb E Z/\sqrt{\mathbb E Z^2}\ge 2/(a+b)$ under the first path law. Marginalization cannot decrease affinity. This proves (15), also with unequal endpoints on every spatial link.

For example, suppose that for some fixed $B<\infty$, $\eta>0$ there are cofinal couplings with $\Pr_\pi(w\le B)\ge\eta$. Put $c=\eta/\cosh(B/2)$. Then $\mathcal C\le(1-c)/(1+c)$ by (14)–(15). If also $\Theta_{P/4}=o(P)$ along those same successes, the selected mass is at least $\frac18\log((1+c)/(1-c))$ for $0<c<1$, by (13). All the constants in this implication are in physical units. It involves two separate experiments with positive measures, namely the overlap of the even laws and the transport of the two bridge endpoint laws.

In particular, zero mass and sublinear curvature as in §9 force the optimal coupling probability of bounded $w$ to go to zero, for each fixed bound. They force the same for the two relative entropy costs taken together. These are necessary consequences. A lower bound on (14) uniformly away from zero is still missing. In particular the number of links in (15) grows with the cutoff.

## 11. More gauge groups

The all-sector proof works for the [compact matrix group action](WILSON_COMPACT_FRAME.md#1-scope-and-normalization) with the same hypotheses on the ordinary continuum hierarchy and selection. There is also a neutral version for **any finite central subgroup** $Z_c$ of order $q_c$, including the entire center of a compact simple gauge group. Take $J$ to average the $q_c^3$ commuting central seam operations. The factor 16 in (9) becomes $2q_c^3$. No change is needed in the physical exponent. Here are details, informed by [the general-center discussion in the worker report, §8](wilson_swarm/results/continuum-20261231T154141062968Z.md).

* The seam characters are now complex phases. Closing with each seam still gives a positive real integral of the unmarked weight. In particular $\operatorname{Tr}(JQ^L)/z\ge q_c^{-3}$. The diagonal Cauchy–Schwarz bound for twists in [the fixed-word comparison](WILSON_NEUTRAL_AUDIT.md#4-rotating-a-marked-twist-in-the-limit) uses only modulus one of the characters. The subsequent spatial averages, rotation and positivity in the diagonal plane concern only the ordinary continuum. Thus the fixed-word comparison under a quarter turn holds for each such twist. One need not assume a twisted marked value is real.
* In the $b$ clock the other two twists give static real positive spatial weights, since the action uses the real trace with the oriented central insertion. The new transfer is positive by the same sandwich of the positive electric kernel. With the other two components fixed, summing over the $b$ component gives $q_c$ times the commuting invariant projection. Reversing a seam convention merely inverts the corresponding element in this sum. Local words commute with that projection away from its seam. This gives exactly the positive weights required in §4.
* For the lower comparison take $v_g$ to be the real part of the twisted expectation of a fixed ordinary-time reflected square. For every $b$, rotate that square to the $b$ clock using the first item. The second item proves $\sum_{g_b} v_g\ge-o(1)$ when the other components are fixed. It also gives $v_g\ge-o(1)$ if $g_b$ is the identity, since the transverse closing is then ordinary. Sum first in component one, retaining only the row with the last two entries trivial. Each individual term in that row is nonnegative up to $o(1)$ by component two. Thus $\sum_g v_g\ge v_{\rm id}-o(1)$. The neutral sum is real since it is a projected reflected trace. This is the required bound at zero displacement, also for the time difference in §5.

In particular the test itself is available for groups with trivial center by taking $J=I$. For each group the physical conclusion still requires that group's actual Wilson continuum construction, the stated symmetries, the spectral passage, a nontrivial theory and a positive rate. A finite-group average by itself gives none of those inputs.

## 12. Reproduction and limitations

~~~sh
python3 -B -W error scripts/check_wilson_one_shift.py | diff -u data/wilson_one_shift.json -
python3 -B -W error scripts/check_wilson_one_shift.py --lean
~~~

The [matrix checks](scripts/check_wilson_one_shift.py) exercise complex spectral entries, signed delays, both transverse orientations, projections, conditional laws, paired bridges, integer displacements, the curvature comparison and both four-state examples. The [Lean file](UnifiedTheory/Audit/WilsonOneShift.lean) and [axiom queries](scripts/CheckWilsonOneShift.lean) cover 26 finite inequalities and identities, including the scalar energy split, the repeated ratio bound and the curvature algebra. The analytic arguments, operator constructions and continuum passage are written proofs for review. The finite examples are diagnostics. No numerical Wilson mass is inferred.
