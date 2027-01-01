# A spatially distributed last set of links on one Wilson cut

[Initial patch bound](WILSON_PATCH_INFORMATION.md) · [One-link question](WILSON_LINK_REVEAL.md) · [Thermal information](WILSON_THERMAL_INFORMATION.md) · [Marked faces](WILSON_RG_EXIT_AUDIT.md)

## 1. What the estimate removes

Take the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson law with probability Haar and coefficient $b$ multiplying $1-\operatorname{Re}U_f$. Use a spatial cube of side $n$ and period $2s$, with $s/n$ bounded above and away from zero, $b\ge1$ and $b=O(\log n)$. Let $X,Y$ be the complete spatial cuts at ticks $0,s$. Write $P$ for the transfer in Perron units, $H_t=\operatorname{Tr}P^t$ in all sectors, $V=n^3$, and use nats.

Divide the cut into $J=k^3$ nearly equal boxes by dividing each spatial circle into $k$ consecutive intervals of lengths differing by at most one. Independently in each box hide **one** link selected uniformly from a fixed list in the central half of that box. Each list has at least $c V/J$ choices, with all candidates across all lists at mutual distance at least eight in the periodic maximum norm on their lower sites. For example take every eighth site in each coordinate within each central half and one preassigned positive link per site. This works for the choices of $k$ below. Orientations can differ between sites. The set of hidden links is $F$, chosen independently of the field. The observed record $R_F$ consists of every other spatial link of $X$. It uses no other times or auxiliary measurements. For fixed $F$ put
$$
           D_F=I(X;Y\mid R_F)=I(X;Y)-I(R_F;Y).
$$

Here are consequences of the finite estimates below.

* If $H_s\le B$ uniformly, for $k=\lfloor c_0 n^{1/2}(\log n)^{1/6}\rfloor$ and sufficiently small constant $c_0>0$,
$$
              \mathbb E_F D_F\le C_B n^{-1/3}\log n .             \tag{1}
$$
  Thus an order $n^{3/2}\sqrt{\log n}$ collection spread over the entire cut can be disclosed last at vanishing **total** information cost. There is a deterministic choice with this bound, and the cost for a random choice vanishes in probability. Neither requires adapting the positions to the actual field.
* Still assuming $H_s\le B$, for $k=\lfloor n^{1/2}\rfloor$,
$$
                      \mathbb E_F D_F\le n^{-1+o(1)} .             \tag{2}
$$
  The same rate holds when $1\le J=o(n^{3/2}\sqrt{\log n})$.
* There is a version allowing a growing earlier pressure. The bounds $\log H_s\le n^\alpha$ for fixed $0\le\alpha<1/2$ and $J=o(n^{3/2}\sqrt{\log n})$ suffice for $\mathbb E_F D_F\le n^{-1+2\alpha+o(1)}$.

The assumption on $H_s$ is a genuine earlier-clock input at the same bare coefficient as the ring. No bound on its first excited eigenvalue is used. A bounded earlier trace on a compact physical range would follow from the reference-pressure hypothesis in [the periodic label estimate](WILSON_THERMAL_INFORMATION.md#1-statement) when its shape conditions apply. The conclusions here concern a dense observed set with **sparse holes** on a single cut. They give no bound for the information already carried by this observed set, no control of a positive fraction of missing links and no mass gap.

The Wilson-specific step is to fill in a missing link using twice its spatial staple field. The resulting change of density has a bounded moment of order strictly above $8/3$ after averaging over the Wilson environment, uniformly in $b$. Randomizing positions inside each box before taking a second moment makes this useful even when the total number of boxes grows.

## 2. The extra information one tick away

Let $Z$ contain both neighboring spatial cuts, all temporal links joining them through tick zero, and all links of $X$ **except the whole candidate list**. Then $Y$ and $X$ are conditionally independent given $Z$ by separation of the two sides of the ring. For $s\ge3$,
$$
 I(Y;Z\mid X)\le \delta,\qquad
 \delta=2\log(H_{2s-2}/H_{2s})\le4\log H_s/s .                   \tag{3}
$$
For detail, use stationary coordinates with cut law $\pi$ and transition density $G_j$ for $P^j$. One can keep raw spatial links using the gauge-projected transition, with independent gauge frames at the cuts. Take as product reference a stationary path of two steps through $X$, including the temporal links, and an independent $Y$ with law $\pi$. Write $X_-,X_+$ for the adjacent cuts and put
$$
       a=G_{s-1}(X_-,Y),\quad d=G_{s-1}(X_+,Y),\quad c=G_s(X,Y).
$$
The actual ring on these variables has density $ad/H_{2s}$ by gluing and cancellation of the Perron factors. The reference conditionally on $X,Y$ makes $a,d$ independent, each of mean $c$. Thus $c^2/H_{2s}$ gives the same $X,Y$ law with conditionally independent local extensions drawn without using $Y$. Relative entropy to this latter law bounds $I(Y;Z\mid X)$ by the chain rule. Each of $a/c,d/c$ has expectation $H_{2s-2}/H_{2s}$ in the ring, by conditional integration. Apply Jensen to their logs. The last bound in (3) follows from convexity of $\log H_t$ on $[s,2s]$ and $H_{2s}\ge1$.

For a value of $X$ or $Z$ respectively let $g(X),g_0(Z)$ be the nonnegative square roots of the conditional densities of $Y$ against spatial Haar, regarded as unit vectors in $L^2$. From conditional independence and relative entropy dominating squared distance between square roots,
$$
             \mathbb E\|g(X)-g_0(Z)\|^2\le\delta .                \tag{4}
$$
All these estimates concern the actual periodic law.

## 3. A fill-in rule using only spatial data

Given $Z$, all candidate links are independent since no two candidates meet one plaquette. For one candidate $e$ write the six plaquette prices as $1-x\cdot v_i$, with unit staple quaternions $v_i$ at the orientation of the link $x$. Write $h$ for the sum of the four spatial staples and $u$ for the sum of the other two. Then $h$ is available from the noncandidate part of $X$. With
$$
       C_b(z)=\int e^{b z\cdot x}\,dx
$$
the true and replacement densities on this link are
$$
  \mu_e(x)=e^{b(h+u)\cdot x}/C_b(h+u),\qquad
  \nu_e(x)=e^{2b h\cdot x}/C_b(2h).
$$
Replace all links of $F$ by independent draws from their $\nu_e$. Denote the resulting cut by $X'$. For each fixed mask the fill-in is an independent channel from $R_F$. The calculation with $Z$ below is used only for its analysis.

Let $L_e=\nu_e/\mu_e$, $c_e=\int (L_e-1)^2\mu_e$. We claim that with $p_0=267/100>8/3$, any set $S$ of candidates satisfies
$$
 \boxed{\displaystyle
     \mathbb E_Z\prod_{e\in S}(1+c_e)
       \le\mathbb E_Z\prod_{e\in S}\int L_e^{p_0}\mu_e\le C^{|S|}.}       \tag{5}
$$
The first inequality is probability norm monotonicity since $1+c_e=\int L_e^2\mu_e\ge1$. The last bound averages over $Z$ in the Wilson law on the full ring.

### The staple estimate

Set $v=|h+u|$, $Q_e=6-v$, $a=|h|$. For $2\le p\le3$,
$$
  \int L_e^p\mu_e=
    \frac{C_b(h+u)^{p-1} C_b((p+1)h-(p-1)u)}{C_b(2h)^p}.
$$
Since $C_b(z)\asymp e^{b|z|}(1+b|z|)^{-3/2}$ by the spherical radial density, the exponential factor is $e^{b F_p}$ with
$$
 F_p=(p-1)v+|(p+1)h-(p-1)u|-2pa
       \le (p-1)\min\{Q_e,v+|u|-a\}.                            \tag{6}
$$
The second bound in the minimum follows by the triangle inequality. For the first set $B'=(p+1)/(p-1)\ge2$ and take a fixed unit axis $w$ for $h$. The function
$$
          2|aw+u|+|B'aw-u|-(1+B')a
$$
is convex in $a\in[0,4]$. At zero it is at most six. At four, convexity in $u$ allows restriction to $|u|=2$. Writing $q=w\cdot u\in[-2,2]$ gives
$2\sqrt{20+8q}+\sqrt{16B'^2+4-8B'q}-4(1+B')$, increasing since its derivative is at least $8/6-4B'/(4B'-2)\ge0$. At $q=2$ it is six. This proves (6).

### The four exterior plaquettes of a three-cube

The six incident plaquette prices sum to at least $Q_e$ for any actual central link. There is a further cost away from the central link. For two staples in different transverse directions, including either sign, the two three-edge paths with the common endpoints of $e$ bound the four **other** faces of the corresponding elementary three-cube. Their squared chord is at most eight times the sum of prices of those four faces. To see this, fill the loop by the four-face disk, transport each face holonomy to one root and multiply, cancelling the shared edges. Bi-invariance bounds chord by the sum of four chords and each squared chord equals twice the price.

All 48 exterior faces from the 12 unordered orthogonal pairs are distinct. In a cube from signed transverse directions $i,j$, the two end faces are transverse squares at the two ends of $e$, specified by both signed directions. Each other exterior face is parallel to $e$, offset by one signed direction and spanning the other with its prescribed sign. These descriptions determine the pair uniquely. They also distinguish every exterior face from the six faces incident to $e$.

Write $z_i$ for the sum of the two opposite staples on transverse axis $i$, $1\le i\le3$, with $z_3=u$. Let $T_e$ be the total price on the six incident and 48 exterior faces. The squared chord sum over all 15 pairs is $36-v^2$. Subtract the three opposite contributions $4-|z_i|^2$. Consequently
$$
 T_e\ge T_*:=Q_e+\frac{24-v^2+\sum_i|z_i|^2}{8}
       \ge \left(\frac32+\frac{v}{12}\right)Q_e .                 \tag{7}
$$
The second step uses $\sum_i|z_i|^2\ge v^2/3$.

Take $p_0=267/100$ and $\lambda=1/1000$. Then $F_{p_0}\le(1-2\lambda)T_*$. Here is a rational check of all four ranges.

* For $v\ge2.1$, the first bound in (6) works since $1.67<0.998(3/2+2.1/12)$.
* For $v\le1.9$ the polynomial $0.998(3/2+v/12)(6-v)-1.67(v+2)$ is decreasing and positive at $1.9$. Use the second bound in (6).
* In the middle range with $|u|\le1.8$, use $v+|u|-a\le2|u|\le3.6$ and $1.67(3.6/3.9)<0.998(3/2+1.9/12)$.
* In the middle range with $|u|\ge1.8$, the extra term in (7) is at least $(1.8^2-2.1^2/3)/8$. This adds at least $(1.8^2-2.1^2/3)/(8\cdot4.1)$ to the lower bound $3/2+1.9/12$ for $T_*/Q_e$. Multiplication by $0.998$ still gives more than $1.67$.

For $a\ge3$ the two lengths $v$ and $|(p_0+1)h-(p_0-1)u|$ in the denominator of the radial prefactor are both at least one. The prefactor is bounded. Otherwise $Q_e\ge1$, and the bounded-degree polynomial cost in $1+b$ is absorbed by $C_\lambda e^{\lambda b T_e}$. Thus $\int L_e^{p_0}\mu_e\le C_\lambda\exp[(1-\lambda)bT_e]$ for every assignment, including the actual link at $e$. The supports of the $T_e$ are disjoint over candidates by their spacing.

### A marked-face bound with any fixed reduction

For every fixed $0<\lambda<1$ and any set of faces $D$ on the present rectangles,
$$
      \log\mathbb E\exp[(1-\lambda)b\textstyle\sum_{p\in D}d_p]
                         \le C_\lambda |D|,\quad d_p=1-\operatorname{Re}U_p .
                                                                    \tag{8}
$$
Here a nonsharp version of [the marked-face estimate](WILSON_SLAB_TRUNCATION.md#2-counting-simultaneously-without-independence) suffices, using only [axial repetition](WILSON_RG_EXIT_AUDIT.md#2-repeating-one-layer-and-choosing-a-signed-vertex). We give the details since a factor $\log b$ in the cost per face would lose the uniform joint moment.

The moment is the partition ratio for couplings reduced to $\lambda b$ on $D$. Choose one coordinate of period $a$ as time in this modified integral, write $D_t$ for multiplication by the within-cut weight and $T_t$ for the crossing kernel with temporal links integrated. The kernel is a product of factors proportional to $e^{c x\cdot y}$ before site gauge projection. Expansion in tensor powers proves positivity and finite trace on spatial Haar space, and independent edge coefficients commute with the simultaneous site rotations. Thus $T_t$ is positive trace class. In the trace product write each layer as
$$
            D_t^{1/2} T_t^{1/2}\ T_t^{1/2} D_{t+1}^{1/2}.
$$
Schatten Hölder with $2a$ equal exponents bounds log partition by the mean over $t$ and $j=0,1$ of $\log\operatorname{Tr}[(D_{t+j}T_t)^a]$. Indeed the $2a$th powers of the half-factor norms are exactly these repeated-layer traces. Apply once in each axis. The result bounds the log partition by an average of homogeneous choices of the six orientation coefficients, each sampled uniformly among its orientation's plaquettes. To see uniformity, in each axis the selected coordinate for an individual face is either $t$ or $t+j$ modulo the period, and the repeated-layer choices in successive axes are independent. Dependence among the six final coefficients does not matter.

On a torus of $W$ sites the chance of selecting any lowered coefficient is at most $|D|/W$. The log homogeneous partition ratio per site upon reducing all coefficients to $\lambda b$ is at most $C_\lambda$. Indeed the original integral has lower bound $e^{-CW}(c b^{-3/2})^{3W+1}$ by fixing a spanning tree and using radius $b^{-1/2}$ on the other links. Dropping all except temporal faces at the first $2s-1$ steps gives the upper bound $(C_\lambda b^{-3/2})^{3W(1-1/(2s))}$ for the reduced integral. At fixed temporal links integrate each open chain of spatial links successively, using the one-link cap integral at each step. The unmatched log cost per site is $O((1+\log b)/s)$. Nonnegative prices give the same upper bound for partial reductions. This proves (8). Apply (8) on the union of $54|S|$ faces using the preceding fixed $\lambda$ to obtain (5).

## 4. Average the masks before bounding the error

For a box $i$ let $C_i$ be its candidate list and $N_i=|C_i|$. Conditional on $Z$, the joint density ratio of the imputed cut to the original one, **after averaging over the chosen positions**, is
$$
   L(Z,X)=\prod_{i=1}^J L^{(i)},\qquad
   L^{(i)}=\frac1{N_i}\sum_{e\in C_i} L_e(X_e).
$$
Indeed one draw from $\nu_e$ replaces one factor of the product density and leaves all other factors unchanged. This comparison concerns the laws of $(Z,X')$ and $(Z,X)$ with the mask integrated out. The observer always knows which position was hidden in each box.

For $p=2$ we use the whole density. For integers $p>2$ let $M=(\min_i N_i)/p$. Define $L^{\rm tr}$ by replacing $L_e$ by $L_e\wedge M$ in this product of averages. This truncation is solely a proof device. It does not change the actual fill-in draws. For $p=2$ put $L^{\rm tr}=L$ and $M=\infty$. Then
$$
   \mathbb E(L^{\rm tr})^p\le \exp(C p^2 J^2/V),\qquad
   0\le\mathbb E(L-L^{\rm tr})\le C J M^{1-p_0}.                \tag{9}
$$
For the second bound condition on $Z$. The factors have mean one before clipping and at most one afterwards. Conditional independence across boxes bounds the product mean loss by the sum of factor mean losses. For an individual candidate the loss has unconditional mean at most $M^{1-p_0}\mathbb E_Z\int L_e^{p_0}\mu_e$ by Markov's inequality. Average per box and use (5).

For $p=2$ use $\mathbb E[(L^{(i)})^2\mid Z]=1+N_i^{-2}\sum_{e\in C_i}c_e$. Conditional independence and (5) give a product of $1+C/N_i$. For higher moments write each truncated factor as its conditional mean plus $N_i^{-1}\sum_{e\in C_i}W_e$, where $W_e$ is the centered clipped ratio. Then $|W_e|\le M$, $\mathbb E[W_e^2\mid Z]\le1+c_e$. In the multinomial expansion all terms with an index occurring exactly once have zero conditional mean. An index with multiplicity $j\ge2$ has moment bounded in absolute value by $(1+c_e)M^{j-2}$. The falling factorial for all centered factors is at most $p$ to their total multiplicity. Removing the total-degree constraint after taking these bounds gives
$$
 \mathbb E[(L^{(i),{\rm tr}})^p\mid Z]
 \le \prod_{e\in C_i}\left(1+(1+c_e)\sum_{j=2}^p
                         \frac{(p/N_i)^j M^{j-2}}{j!}\right)
 \le \prod_{e\in C_i}(1+C (1+c_e) p^2/N_i^2).
$$
Multiply over boxes, expand and use (5) on each subset. This costs $\exp(Cp^2\sum_i 1/N_i)$ as required.

For a fixed $F$ write $g_F(R_F)$ for the conditional square root of the $Y$ density given the record, and $d_F=\mathbb E\|g(X)-g_F(R_F)\|^2$. We claim
$$
 \boxed{\displaystyle
     \mathbb E_F d_F\le
        4\delta+8\delta^{1-1/p}\exp(Cp J^2/V)+C J M^{1-p_0}=:D_* .}           \tag{10}
$$
Let $v=\mathbb E[g(X)\mid R_F]$. Pointwise $g_F\ge v\ge0$ by conditional Jensen. Hence $d_F\le2\mathbb E(1-\|v\|^2)$. This last expectation without the factor two is the minimum squared prediction error of $g(X)$ from $R_F$. It is at most the error using $g(X')$, because the new draws are independently generated from the observed record for this fixed mask.

Now average and split the squared distance between $g(X)$ and $g(X')$ at $g_0(Z)$. Put $U(Z,X)=\|g(X)-g_0(Z)\|^2\in[0,2]$. The resulting bound is
$$
           \mathbb E_F d_F\le4\mathbb E U+4\mathbb E (L U).
$$
By Hölder, (9) and (4), $\mathbb E(L^{\rm tr}U)$ is at most $\exp(CpJ^2/V)\,2^{1/p}\delta^{1-1/p}$. The rest costs at most $2\mathbb E(L-L^{\rm tr})$. This proves (10).

## 5. From prediction error to all the remaining information

Let $r$ be the actual joint density of $X,Y$ against the product $\rho$ of their actual marginals. At fixed mask let $q=\mathbb E_\rho[r\mid R_F,Y]$. Then
$$
     D_F=\int r\log(r/q)\,d\rho,\qquad
     d_F=\int (\sqrt r-\sqrt q)^2\,d\rho .
$$
We first give a uniform likelihood tail at every fixed mask. The opposite-cut square-root kernel is $K=P^s/\sqrt{H_{2s}}$ in Haar coordinates. Denote the joint and marginal Haar densities by $w,w_1,w_2$. The kernel $w/\sqrt{w_1w_2}$ has operator norm one, since it is a conditional expectation conjugated by the square roots of the marginals. Pair it against $K=\sqrt w$ pointwise under the trace pairing, using positivity of $P$ for the trace norm of $K$. This proves
$$
                \int r^{3/2}\,d\rho\le H_s/\sqrt{H_{2s}}\le H_s .
$$
This is the [thermal information tail](WILSON_THERMAL_INFORMATION.md#3-a-uniform-information-tail) specialized to complete cuts. Since $\int r q^{-1/2}\,d\rho=\int\sqrt q\,d\rho\le1$, Cauchy–Schwarz gives
$$
                  \int r(r/q)^{1/4}\,d\rho\le\sqrt{H_s}.         \tag{11}
$$
All densities can be taken strictly positive at fixed cutoff.

For $A\ge2$ use $x\log x-x+1\le C(1+\log A)(\sqrt x-1)^2$ on $[0,A]$. The quotient by the last square is bounded on $[0,4]$ by continuity at one, and $x\le4(\sqrt x-1)^2$ above four. For $x>A$ use $x\log x\le C A^{-1/8}x^{5/4}$. Integrate with $x=r/q$ under $q\,d\rho$ and use (11). With $A=(e\sqrt{H_s}/D_*)^8$ whenever $0<D_*\le1$, averaging proves
$$
        \boxed{\displaystyle
      \mathbb E_F D_F\le C D_*\log(e\sqrt{H_s}/D_*) .}             \tag{12}
$$
When $D_*=0$ the two densities coincide almost surely for every mask of positive probability. In particular (12) controls the actual entropy loss from all possible readings of the missing links, including rare observations.

For (1) take $p=2$ and $J\le c_0^3 n^{3/2}\sqrt{\log n}$. Equation (3) gives $\delta=O_B(1/n)$, and $c_0$ small enough makes the exponential in (10) at most $n^{1/6}$. Thus $D_*=O_B(n^{-1/3})$, proving (1) by (12). For (2) and its growing-pressure version put $a_n=J^2/V=o(\log n)$ and take
$$
                   p=\left\lfloor\sqrt{\frac{\log n}{1+a_n}}\right\rfloor.
$$
This tends to infinity and $p a_n=o(\log n)$. Here $M\gtrsim n^{3/2}/\log n$ since $p\le\sqrt{\log n}$. Consequently $J M^{1-p_0}\le n^{(3/2)(2-p_0)+o(1)}=o(1/n)$ by $p_0>8/3$. For $\log H_s\le n^\alpha$ the bound in (10) is at most $n^{-1+\alpha+o(1)}$ and (12) gives the stated rate. With $H_s\le B$ this gives (2), allowing a constant multiplier on $\log H_s$ in the case $\alpha=0$.

## 6. Disclosure order

In any order that discloses $R_F$ first, the sum of all subsequent one-link conditional informations is exactly $D_F$ by the chain rule. These last links can themselves be ordered arbitrarily. In the ordinary unconditioned ring the [fitted entropy sum](WILSON_LINK_REVEAL.md#12-conditional-moments-inside-geminis-restricted-slabs) over this suffix differs from its actual information by at most the full tolerance $\zeta$, by the same two one-link approximation bounds summed just over the suffix. The proof uses the same spatial cut throughout. The two neighboring time cuts are integrated out in the comparison.

The [initial growing-patch estimate](WILSON_PATCH_INFORMATION.md) controls an early part of the disclosure order. Equations (1)–(2) control a spatially distributed final part. The intermediate disclosures can still carry all the physical signal. No upper estimate below the one-size threshold on their total cost is proved here.

[Finite checks](scripts/wilson_same_cut.py) · [Record](data/wilson_same_cut.json). The script verifies the four rational margins, the three-cube face incidences, finite examples of mask averaging and the higher-moment expansion. These checks do not prove the Wilson estimates or bound the earlier thermal trace.
