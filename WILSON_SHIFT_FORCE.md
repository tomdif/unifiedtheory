# Measuring the response at the newly exposed Wilson link

31 December 2026 · Proof for review · [Advancing cut](WILSON_SHIFT_FLOW.md) · [One-shift conclusion](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) · [Lean](UnifiedTheory/Audit/WilsonShiftForce.lean) · [Checks](scripts/check_wilson_shift_force.py) · [Record](data/wilson_shift_force.json)

## 1. A test using ordinary fields

Work on the ordinary isotropic periodic four-dimensional $SU(2)$ Wilson cube, coefficient $\beta>0$ multiplying the real half-trace. The physical period is $P$, with $D$ ticks per unit, $L=PD=2n\ge8$ and $M=3L^3$ spatial links per slice. Let $H$ be a half-period spatial translation and $V_H$ its operator. For the ordinary gauge-projected transfer $Q$, set
$$
  \chi=\frac{\operatorname{Tr}(V_H Q^L)}{\operatorname{Tr}Q^L},
  \qquad \delta=1-\chi,\qquad \rho=\frac{1-\chi}{1+\chi}.
$$
All sectors are included. Fix the anchor $Y=X_0$. From times $i=1,\ldots,n-1$, move one spatial link at a time from the old to the new slice using the common temporal frame of [the advancing cut](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube). Use any fixed order at each step. There are $N=(n-1)M$ moves, indexed $0\le j<N$. At cut $j$, including the final cut $N$, define the **signed** score
$$
         W_j=\frac{A_j-B_j}{A_j+B_j},\qquad
               v_j=\mathbb E_0 W_j^2 .
$$
Here $A_j,B_j$ are the incoming integrals from $Y,HY$ at that cut, evaluated on an ordinary sample. The subscript $0$ always means the original periodic law.

For one move let $u$ be the old quaternion and $w$ the newly exposed one. Let $C$ contain the common cut entries and the anchor. Write $A_j=A_j(C,u)$ and similarly for $B_j$. Define
$$
 \begin{split}
 \pi_+(du)&\ \propto\ A_j(C,u)e^{\beta u\cdot w}\,du,\qquad
 \pi_-(du)\ \propto\ B_j(C,u)e^{\beta u\cdot w}\,du,\\
 b_\pm&=\int u\,d\pi_\pm,\qquad
 g_j=\frac\beta2(1-W_{j+1}^2)(b_+-b_-).
 \end{split}                                                       \tag{1}
$$
The measures in (1) are each normalized to probability. The vector $g_j$ is the derivative of the **new** score in the four real coordinates of $w$ in this integral. The denominator below refers to the **old** score. No derivative of an unknown equilibrium eigenfunction is needed.

Choose $j$ uniformly, independently of the ordinary field, writing $\mathbb E_{\rm av}$ for this joint expectation. Define the dimensionless response
$$
                    G=\sqrt{\frac{DM}{\beta v_j}}\ |g_j| .
$$
The denominators are positive by §§2–3. The first theorem is the finite bound
$$
 \boxed{\displaystyle
  \frac{-\log \rho+4}{P}\ \ge\
       \left(\frac12-\frac1{PD}\right)
           \frac{(\mathbb E_{\rm av}G)^2}{3+5/\sqrt N}.}              \tag{2}
$$
Under the [one-shift extraction and reconstruction hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) this gives
$$
 \boxed{\displaystyle
 m_{\rm phys}\ \ge\ \frac16
        \left(\limsup_P\limsup_D\mathbb E_{\rm av}G\right)^2.}       \tag{3}
$$
Indeed $-\log\rho=-\log\delta+\log(1+\chi)$ with $0<\log(1+\chi)\le\log 2$. All limits use the retained cubes. Bounds (2) and (3) also hold for the tangent projection of $g_j$ on the unit sphere.

The scale in this test can be stated without derivatives. A positive cofinal lower bound on the average of
$$
       \sqrt{\beta DM}\,(1-W_{j+1}^2)|b_+-b_-|/\sqrt{v_j}
$$
would give a gap. The average uses **ordinary samples and uniformly selected positions**. The quantities being computed still use full incoming slabs. Section 5 proves a stronger test for rare large responses, with only a logarithmic loss in their probability. A [two-step rectangle](WILSON_SHIFT_RECTANGLES.md) gives a scalar gauge-invariant test for this response. Four rectangles together preserve the full one-link information. The positive lower bound on the actual response remains open.

## 2. Passing from a random closing to the ordinary measure

Use the [two-sign closing](WILSON_SHIFT_RELAXATION.md#2-an-auxiliary-random-closing). Before weighting, choose fair independent signs $\sigma,\tau$ and Haar anchor $Y$, put $Y_+=Y$, $Y_-=HY$, and run the product of $L$ Wilson kernels from $Y_\sigma$ to $Y_\tau$. Integrate all interior variables against Haar, with the temporal links restored in each step. Denote this normalized law by $\mu$ and write $\mathbb E$ for its expectation. Its partition function is $\operatorname{Tr}(JQ^L)$ for $J=(I+V_H)/2$. Composition gives
$$
      p=2\Pr(\sigma=\tau)=1+\rho,\qquad
      \mathbb E\sigma\tau=\rho,\qquad 0<\rho<1 .
$$
Strictness follows from [the injectivity argument](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube).

At the start of tick $i$ retain $Y,\tau$, the old slice, all future slices and all time links from $i$ on. Within that tick forget the processed old links successively. At its end also forget that step's temporal links. This gives decreasing fields $\mathcal F_j$. The links already exposed on the new slice use the actual temporal frame. Integrating out the past leaves incoming weights $A_j,B_j$. At the next move these are integrated against $e^{\beta u\cdot w}du$. At a tick boundary the ratio is independent of the forgotten frame by gauge invariance, and the common spatial half weight cancels. Thus
$$
 \begin{aligned}
 \mathbb E[\sigma\mid\mathcal F_j]&=W_j,&
 \xi_j&=\mathbb E W_j^2,&
 \xi_N&=\rho,\\
 d_j&=\xi_j-\xi_{j+1}=\mathbb E(W_j-W_{j+1})^2,&
 B_j^{(2)}&=\mathbb E[W_N^2(W_j-W_{j+1})^2],&
 \sum_{j<N}B_j^{(2)}&\le\rho.                                      \tag{4}
 \end{aligned}
$$
The midpoint identity is the ratio of the squared Hilbert–Schmidt norms of $(I-V_H)Q^n$ and $(I+V_H)Q^n$. For the last inequality the weighted sum telescopes to $\mathbb E W_N^2(W_0^2-W_N^2)$ by conditioning on $\mathcal F_{j+1}$. Here $j=0$ already means tick one.

For each move let $\mathcal F_j^+$ be the intermediate field just after dropping $u$ and **before** dropping any frame. Then $\mathcal F_{j+1}\subseteq\mathcal F_j^+\subseteq\mathcal F_j$ and $\mathbb E[\sigma\mid\mathcal F_j^+]=W_{j+1}$ too. This convention keeps $w$ observable even on the last move in a tick.

Write $W=W_j$, $W'=W_{j+1}$. For an $\mathcal F_j^+$-measurable reading $f$ using just the anchor and the first half up to $X_n$, even under $Y\leftrightarrow HY$ and independent of the sign labels as a function, one has
$$
 p\mathbb E_0 f=\mathbb E[(1+\sigma\tau)f]
               =\mathbb E[(1+W'\tau)f]=\mathbb E[(1+W'W_N)f].      \tag{5}
$$
At agreement relabel $Y$ when both signs are negative. Next use the tail field and then the conditional mean of $\tau$ given the anchor and first half, which is $W_N$ by symmetry. For a reading at the old cut use $W$ in place of $W'$. In particular
$$
 p v_j=\xi_j+\mathbb E W^3 W_N,\qquad
 h_j=pv_j/\xi_j\ge7/8,\qquad |h_j-1|\le a_j=\sqrt{\rho/\xi_j}.       \tag{6}
$$
The last estimate uses Cauchy–Schwarz and $|W|\le1$. For the lower bound use
$b w z\ge(wz-z^2)/2-w^2/8$ for $0\le b\le1$, whose two endpoint differences are $(w\mp2z)^2/8$. Put $b=W^2,w=W,z=W_N$, with $\mathbb E W W_N=\mathbb E W_N^2$.

## 3. A comparison for any statistic of the dropped link

Let $\Delta_j=\mathbb E[(W-W')^2\mid\mathcal F_j^+]$. For any readings $f_j$ as in (5) satisfying $0\le f_j\le\Delta_j$,
$$
              \boxed{\displaystyle
              \sum_{j<N}\frac{\mathbb E_0 f_j}{v_j}
                           \le -\log\rho+4 .}                       \tag{7}
$$
Indeed put $q_j=\mathbb E_0 f_j/v_j$, $D_j=d_j/\xi_j$, $T_j=B_j^{(2)}/\rho$. By (4)–(5) and weighted Cauchy–Schwarz,
$$
 h_j q_j\le D_j+c_j,\qquad
 c_j=\frac{\sqrt{d_j B_j^{(2)}}}{\xi_j}
       =a_j\sqrt{D_j T_j},\qquad 2c_j\le a_jD_j+T_j.
$$
Here $\mathbb E W_N^2 f_j\le B_j^{(2)}$ since $W_N$ is retained. Using (6) gives
$$
 7(q_j-D_j)\le12 a_jD_j+4T_j
       \le24(a_{j+1}-a_j)+4T_j .
$$
The second bound uses $D_j=1-(a_j/a_{j+1})^2$ and $a_j\le a_{j+1}$. Sum, using $a_N=1$, $\sum T_j\le1$ and $\sum D_j\le\log(\xi_0/\rho)$. This proves (7). For $f_j=\Delta_j$ the same argument bounds $\sum|q_j-D_j|\le4$ because the uncorrected term in $h_jq_j$ is exactly $D_j$.

Conditionally on $\mathcal F_j^+$ the old link has law $\pi=\lambda\pi_++(1-\lambda)\pi_-$ with $\lambda=(1+W')/2$. The signed measure $(W-W')\,d\pi$ equals $(1-W'^2)(d\pi_+-d\pi_-)/2$ by Bayes' formula. Consequently
$$
 \begin{aligned}
  \mathbb E[(W-W')(u-w)\mid\mathcal F_j^+]&=g_j/\beta,\\
  F_j=\beta|u-w|^2=2\beta(1-u\cdot w),\quad
  K_j=\mathbb E[F_j\mid\mathcal F_j^+],&\qquad
             \frac{|g_j|^2}{\beta K_j}\le\Delta_j .                 \tag{8}
 \end{aligned}
$$
Differentiating only the factor $e^{\beta u\cdot w}$ in the two incoming integrals proves the derivative interpretation in (1), using the ambient extension off the sphere. All the scalar bounds in (8) are invariant under relabeling the anchor. The conditional price $K_j$ is strictly positive since the link laws have positive densities. It follows that
$$
 \frac{-\log\rho+4}{P}\ \ge\
   \left(\frac12-\frac1{PD}\right)\mathbb E_{\rm av}\frac{G^2}{K_j}.
                                                                    \tag{9}
$$
Another admissible reading in (7) is $(1-W'^2)^2\operatorname{TV}(\pi_+,\pi_-)^2$, the square of the conditional mean absolute deviation $\mathbb E[|W-W'|\mid\mathcal F_j^+]$. Total variation here means half the $L^1$ distance. This yields (9) with $G^2/K_j$ replaced by $DM$ times this reading divided by $v_j$.

## 4. The cost of the temporal plaquette

Both closing laws satisfy the same exponential moment estimate, for $0<t<1/2$,
$$
 \max(\mathbb E e^{tF_j},\mathbb E_0 e^{tF_j})
                  \le C_t=(1-2t)^{-3/2}.                          \tag{10}
$$
To see this absorb the constant $e^{-\beta}$ per plaquette into the transfer. In the marked step alone, lower the coefficient of this face to $(1-2t)\beta$, obtaining $Q_t$. The [one-link convolution order](WILSON_FACE_LAPLACE_ORDER.md#2-order-of-a-convolution-and-its-use-in-a-trace), tensoring and compressing by the gauge projection give $0\preceq Q_t\preceq C_t Q$. The multiplier in the mixed trace is $JQ^{L-1}\succeq0$ as $J$ commutes with $Q$. Thus
$$
       \mathbb E e^{tF_j}
        =\frac{\operatorname{Tr}(JQ^{L-1}Q_t)}
               {\operatorname{Tr}(JQ^L)}\le C_t.
$$
No commutation between $J$ and $Q_t$ is required. Take $J=I$ for the ordinary trace. Differentiating at zero from the right gives a mean at most $3$. The second moment is at most $25$ since $\sup_{x\ge0}x^2 e^{-x/4}=64/e^2$ and $C_{1/4}=2\sqrt2$.

The two stages of conditioning matter. From (5) and its old-cut version,
$$
 p(\mathbb E_0 K_j-\mathbb E_0 F_j)=\mathbb E[(W'-W)\tau F_j].
$$
Indeed $F_j$ is measurable before forgetting $u$, while $W'\tau$ is measurable afterward. Cauchy–Schwarz gives $\mathbb E_0 K_j\le3+5\sqrt{d_j}$. Since $\sum d_j\le1$, $\mathbb E_{\rm av}K_j\le3+5/\sqrt N$. A final application of Cauchy–Schwarz in (9) proves (2).

### A test using only the scalar plaquette trace

Set $S=1-u\cdot w$ and use the radial component
$$
 G_{\rm rad}=\sqrt{\frac{DM}{v_j}}\,|w\cdot g_j|
 =\frac12\sqrt{\frac{DM}{v_j}}(1-W'^2)
           |\pi_+(\beta S)-\pi_-(\beta S)|.
$$
This requires the two conditional means of one gauge-invariant plaquette action. With $K_{2,j}=\mathbb E[F_j^2\mid\mathcal F_j^+]$, (8) implies
$$
 \mathbb E[(W-W')F_j\mid\mathcal F_j^+]=-2w\cdot g_j,\qquad
              4(w\cdot g_j)^2/K_{2,j}\le\Delta_j .
$$
Apply the previous comparison to $F_j^2$ using the uniform fourth moment from (10). It gives $\mathbb E_{\rm av}K_{2,j}\le25+O(N^{-1/2})$. Thus (7) and Cauchy–Schwarz imply under the same continuum assumptions
$$
 m_{\rm phys}\ \ge\
      \frac{2}{25}\left(\limsup_P\limsup_D
                                \mathbb E_{\rm av}G_{\rm rad}\right)^2.
                                                                    \tag{11}
$$
This uses the smaller scale of radial fluctuations. The factor $1/\sqrt\beta$ in $G$ has disappeared. A scalar statistic may still discard the entire difference if only the directions are informative.

## 5. Large responses on small sets

There is a stronger form of (3). For each fixed $0<t<1/2$,
$$
        \mathbb E_{\rm av}\exp(tK_j)\le C_t+o(1)\qquad(N\to\infty). \tag{12}
$$
In fact conditional Jensen with the nonnegative factor $1+W'\tau$ bounds $p\mathbb E_0\exp(tK_j)$ by $\mathbb E[(1+W'\tau)\exp(tF_j)]$. Subtract $p\mathbb E_0\exp(tF_j)$ and use Hölder with conjugate $a,b$, $1<b\le2$, $bt<1/2$. The excess is at most $(2^{a-2}d_j)^{1/a} C_{bt}^{1/b}$. The average error is $O_t(N^{-1/a})$.

Let $G^*(r)$ be the nonincreasing quantile of $G$ under the ordinary field and position experiment, $0<r<1$. Then
$$
 \boxed{\displaystyle m_{\rm phys}\ \ge\
      \frac t2\limsup_P\limsup_D
        \int_0^1 \frac{G^*(r)^2}{\log(C_t/r)}\,dr .}               \tag{13}
$$
From (12) the analogous decreasing quantile of $K_j$ is at most $\log((C_t+o(1))/r)/t$. For the product $G^2(1/K_j)$ the smallest average with the two marginals fixed comes from pairing decreasing $G^2$ with increasing $1/K_j$. Indeed integrate intersections of upper level sets, which have measure at least the positive part of the sum of the two measures minus one, with equality under that pairing. The denominator can be replaced with $\log(C_t/r)$ with relative error $o(1)$ uniformly since $\log C_t>0$. Apply (9).

For a moving threshold $z>0$ with $s=\Pr_{\rm av}(G\ge z)>0$, (12) and conditional Jensen give $\mathbb E_{\rm av}[K_j\,1_{G\ge z}]\le (s/t)\log((C_t+o(1))/s)$. Hence a simpler bound is
$$
 m_{\rm phys}\ge\frac t2\limsup_P\limsup_D
                     \frac{z^2 s}{\log(C_t/s)}                     \tag{14}
$$
with value zero for the fraction if $s=0$. In particular a zero selected mass forces every moment $\mathbb E_{\rm av}G^q$ with fixed $0<q<2$ to vanish in the ordered limits. This follows also by Hölder on $(G^2/K_j)^{q/2}K_j^{q/2}$ and (12). No uniform second moment conclusion follows from this Hölder argument alone.

## 6. Exact loss from the overlap of two one-link laws

There is a different normalization for which the closing correction disappears entirely. Define $s_j=\mathbb E_0 W_j$ and let $p_\pm$ be densities of (1) relative to probability Haar. Write $\bar p=\lambda p_++(1-\lambda)p_-$, and define the overlap
$$
 H_j=\int\frac{p_+p_-}{\bar p},\qquad
 1-H_j=\lambda(1-\lambda)\int\frac{(p_+-p_-)^2}{\bar p}\in[0,1].
                                                                    \tag{15}
$$
Multiply out the second integrand and use $\int p_+=\int p_-=1$. From the signed measure identity preceding (8),
$$
 \Delta_j=(1-W'^2)(1-H_j),\qquad
 \mathbb E_0[W\mid C,w]=1-(1-W')H_j.
$$
For the second equality the ordinary backward law of $u$ is exactly $\pi_+$, and $1-W=(1-W')p_-/\bar p$. At fixed $w$ one may push both link laws forward by $u\mapsto uw^{-1}$, since this preserves Haar. Thus (15) uses a full temporal plaquette in its common frame. Keeping only its trace need not preserve (15).

For the odd reading $W_j$, agreement of signs gives $p s_j=\mathbb E[(\sigma+\tau)W_j]=\xi_j+\rho$. In the last equality $\tau$ is retained by $\mathcal F_j$. In particular $1\ge s_0\ge\cdots\ge s_N=2\rho/(1+\rho)=\delta>0$. We have proved the exact identities
$$
 \begin{aligned}
  s_j-s_{j+1}
      &=\mathbb E_0[(1-W')(1-H_j)]=d_j/p,\\
  \mathcal I=-\log\delta
      &=-\log s_0+\sum_{j<N}-\log\left(1-
          \frac{\mathbb E_0[(1-W')(1-H_j)]}{s_j}\right).            \tag{16}
 \end{aligned}
$$
No comparison constant is lost in (16). For example a sufficient physical test with no derivatives is
$$
 m_{\rm phys}\ \ge\
       \frac12\limsup_P\limsup_D
       \mathbb E_{\rm av}\frac{DM(1-W')(1-H_j)}{s_j}.              \tag{17}
$$
This last implication uses $-\log(1-x)\ge x$. It can underestimate a large single drop. The conditional laws use the same cut with different anchors $Y,HY$. Consecutive cuts differ by one link. Conditioning instead on every other raw link would make the two distributions identical once that link is away from the anchor.

## 7. Recovering the deficit from finitely many conditional moments

The weights $W'$ in (16) can themselves be recovered along an ordinary field from conditional data. This gives a uniform approximation statement on the actual interacting cube. Set
$$
 k=\lceil64(1+\beta+\log L)\rceil,\qquad d=k-1 .
$$
Use the following input on each ordinary trajectory.

* At each move use the two lists of moments through degree $d$ of the quaternion $uw^{-1}$ under (1), evaluated at the common cut $(C,w)$. This is equivalent to moments of $u$ at fixed $w$.
* For initialization use $M$ lists of one-link moments through the same degree in the one-step gauge integral described below.

There is an explicit function $\widehat U$ of these lists and the trajectory, taking values in $[0,1]$, for which
$$
           \boxed{\displaystyle
        \left|\mathbb E_0\widehat U^2-\delta\right|\le3L^{-28}.}    \tag{18}
$$
The polynomial degree is $O(\log L)$ when $\beta=O(\log L)$. This counts angular resolution only. The conditioning data include the whole moving cut and the two separate past integrals. The theorem assumes exact moments and gives no running time for obtaining them.

### The likelihood ratio along a trajectory

Write $\ell_j=\log(B_j/A_j)$ at the actual cut. At the old link value $u$ we have the pointwise recursion
$$
          \ell_{j+1}=\ell_j+\log p_+(u)-\log p_-(u).                \tag{19}
$$
Indeed the ratio of the two conditional densities is $(A_j/B_j)(B_{j+1}/A_{j+1})$ by cancellation of the temporal kernel. This holds across every tick boundary. There is no independence premise in (19).

For initialization write $x=X_1$ and
$$
        T(y)=\int\exp\left(\beta\sum_e y_e\cdot x_e^g\right)dg,
        \qquad \ell_0=\log T(HY)-\log T(Y).
$$
Spatial weights cancel since the total spatial action is translation invariant. Change $Y$ to $HY$ one link at a time, keeping $x$ fixed. At a change $a\to b$ on edge $e$, remove the factor at $e$ from the integrand, keeping all other links of the partly changed anchor. Normalize this remaining measure on $g$ and let $\nu$ be the law of $q=x_e^g$. The log increment is
$$
             \log\nu(e^{\beta b\cdot q})-\log\nu(e^{\beta a\cdot q}).
                                                                    \tag{20}
$$
This defines the $M$ initial lists. No spatial weights for partially edited anchors enter (20).

### A relative bound uniform in both boundary fields

Each density in (19), before its scalar normalization, is a positive mixture of $\exp(\beta u\cdot h)$ with $|h|\le6$. To see this, condition on all the integrated variables before doing the $u$ integral. One old spatial link enters four spatial faces, one incoming temporal face and one outgoing temporal face. The two spatial half weights together give one full spatial weight. Each oriented staple contributes a linear form of unit norm in the quaternion, also when the orientation is reversed. No face contains the same link twice for the indicated periods. Positive integration over the remaining variables gives the claimed mixture.

Let $\Pi_d$ be the orthogonal projection under probability Haar on $S^3$ onto restrictions of polynomials of degree at most $d$. Its value on a density is determined by the indicated moments. In an orthonormal basis the diagonal of its projection kernel is rotation invariant and hence equal to the dimension $r_d$. The homogeneous harmonic spaces in four dimensions have dimensions $\binom{\ell+3}3-\binom{\ell+1}3=(\ell+1)^2$, by splitting off the multiples of the squared radius. Thus $r_d=\sum_{\ell=0}^d(\ell+1)^2\le k^3$. Cauchy–Schwarz gives $\|\Pi_d\|_{\infty\to\infty}\le\sqrt{r_d}$.

Replace $p_\pm$ by $\Pi_d p_\pm$. For a single exponential the degree $d$ Taylor remainder in absolute value is at most $e^{6\beta}(6\beta)^k/k!$, and the exponential is at least $e^{-6\beta}$. Integrate against the same positive mixing weights for both estimates. Applying $I-\Pi_d$ to the remainder and cancelling the scalar normalization gives
$$
 \sup_u\frac{|p_\pm(u)-\Pi_d p_\pm(u)|}{p_\pm(u)}
   \le (1+\sqrt{r_d})e^{12\beta}\frac{(6\beta)^k}{k!}
   \le e^{-k/2}\le L^{-32}.                                       \tag{21}
$$
Indeed $k!\ge(k/e)^k$, $6e\beta/k<1/3$, $12\beta\le3k/16$ and $1+k^{3/2}\le e^{k/4}$ for $k\ge64$. In particular the projected densities are positive. In (20) simply replace the exponentials by their degree $d$ Taylor polynomials and integrate using the moments. The same relative bound holds with $|h|\le1$ and no projection factor.

### Accumulated error and the order of limits

Each log incurs an error at most $2 L^{-32}$. Denote the resulting prefix sums by $\widehat\ell_j$. Uniformly in $j$,
$$
 |\widehat\ell_j-\ell_j|\le4(M+N)L^{-32}=6L^{-28}.
$$
Take $\widehat U=(1-e^{\widehat\ell_N})_+$. The function $z\mapsto (1-e^z)_+^2$ is globally $1/2$-Lipschitz. At the midpoint $\mathbb E_0 (1-e^{\ell_N})_+^2=\delta$ by [the kernel square identity](WILSON_SHIFT_FLOW.md#2-moving-the-cut-on-the-actual-periodic-cube), proving (18).

For example set $\widehat\delta=\min(1,\mathbb E_0\widehat U^2+3L^{-28})$. Then $\delta\le\widehat\delta\le\delta+6L^{-28}$. Consequently the ordered rates agree exactly,
$$
     \limsup_P\limsup_D\frac{-\log\widehat\delta}{P}
        =\limsup_P\limsup_D\frac{-\log\delta}{P}.                  \tag{22}
$$
For each fixed $P$ the two inner lower limits of the deficits agree, including when they are zero. Apply the decreasing continuous extended logarithm to those lower limits. A joint diagonal could lose this property. The one-shift argument gives a lower bound on physical mass by (22) under its hypotheses. There is no converse from the physical mass to this particular shift rate.

## 8. Checks and remaining question

The [Lean file](UnifiedTheory/Audit/WilsonShiftForce.lean) checks 16 finite deductions, including the denominator comparison, the correction budget, the telescoping step and the conversion to the physical clock. The probability identities, the convolution comparison, the moment reconstruction and the continuum argument are mathematical arguments for review.

~~~sh
python3 -B -W error scripts/check_wilson_shift_force.py | diff -u data/wilson_shift_force.json -
python3 -B -W error scripts/check_wilson_shift_force.py --lean
~~~

The exact examples are eight finite spectator rings with a half translation, a nonconstant spatial weight and 68 moves across their cuts. The replay computes 8,768 conditional laws and checks both likelihood increments in each. Numerical tests concern one-link coefficients, atomic incoming distributions on the sphere, and the explicit truncation bound. They do not measure a physical rate for the four-dimensional theory.

**Missing estimate.** At a fixed physical lag the two histories may give almost identical predictions about each plaquette. To use (17), their normalized loss of overlap must add up to a positive amount per unit physical length. Neither the upper tail control of the price nor the angular truncation bounds the size of this difference from below. See also [the simultaneous pair test](WILSON_SHIFT_PAIR_FORCE.md) and [which lags and scores matter](WILSON_SHIFT_DROP_WINDOW.md).
