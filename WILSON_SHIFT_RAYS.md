# Transport of temporal plaquettes under a Wilson sweep

31 December 2026 · Proof for review · [Angular mass test](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps) · [Two spatial circles](WILSON_SHIFT_RECTANGLES.md#5-a-test-with-a-known-answer-and-refining-spatial-circles) · [Checks](scripts/check_wilson_shift_rays.py) · [Record](data/wilson_shift_rays.json)

The [single-sweep proof](WILSON_RAY_RESPONSE.md) uses this rule and only adjacent covariances. The [winding-loop argument](WILSON_RAY_CORRECTIONS.md) examines the rotations in four dimensions.

## 1. An exact update on the four-dimensional field

Use the original periodic four-dimensional $SU(2)$ lattice with isotropic coefficient $\beta$, every sector included. In the [two-ended test](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends) set $h=1$. The following update is an alternative to the orthogonal reflection there. In each sweep keep the time links fixed. At even times update the four spatial colors in sequence, then do the same at odd times. Use one common temporal frame along each open interval under discussion.

For a spatial link $x$ let $l,r$ be the same link one tick earlier and later, transported by the actual time links. Let $B$ be the sum of its four spatial staples, and $H_x=l+r+B$. In the local Boltzmann exponent $\beta x\cdot H_x$ all six staples have the same orientation as $x$. Put
$$
   s=H_x/|H_x|,\qquad r'=s l^{-1}s,\qquad
   x'=l x^{-1} r',\qquad \Delta=r^{-1}r'.                          \tag{1}
$$
If $H_x=0$ use $r'=r$. These are products of unit quaternions in the displayed order. At fixed exterior, $x\mapsto l x^{-1}r'$ is an orthogonal transformation of $\mathbb R^4$ fixing $s$ when defined. It preserves normalized Haar measure and the full conditional density. Its inverse is $x'\mapsto r'(x')^{-1}l$. The formulas are equivariant under independent gauge changes at the ends, by cancellation of adjacent gauge matrices. Within a color and time parity all the updated links have disjoint incident face sets. Thus each batch is stationary. This is sufficient for the [angular inequality (9)](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps).

For a given spatial edge in a temporal frame let $b_i=x_i^{-1}x_{i+1}$ be its temporal plaquette in that frame. At a change of $x_i$,
$$
 \boxed{\displaystyle
    b_{i-1}'=b_i\Delta,\qquad
    b_i'=\Delta^{-1} b_i^{-1} b_{i-1} b_i .}                        \tag{2}
$$
Their product is preserved. In particular the first outgoing plaquette receives the next incoming plaquette multiplied by a rotation determined entirely by the other links.

### The rotations along a trajectory

Number the time-parity batches $u=1,2,\ldots$, with even times active first. Use superscript $(u)$ for the state after batch $u$, and $\Delta_i^{(u)}$ for the rotation computed **at the update** within that batch. For a site $t$ active at batch $m$,
$$
 \begin{aligned}
   b_{t-1}^{(m)}&=b_{t+m-1}^{(0)}
                    \prod_{u=1}^{m}\Delta_{t+m-u}^{(u)},\\
   x_t^{(m)}
      &= x_{t-m}^{(0)}\prod_{j=1}^{m}
         \left[b_{t-m+2j-1}^{(0)}
               \prod_{u=1}^{j}\Delta_{t-m+2j-u}^{(u)}\right].
 \end{aligned}                                                     \tag{3}
$$
Products are ordered from left to right with the index increasing. The first identity iterates (2) along the incoming diagonal. The second iterates $x_t^{(m)}=x_{t-1}^{(m-1)}b_{t-1}^{(m)}$ and substitutes the first. Work on intervals whose required transport fits in a single temporal frame without winding, as is possible on the macroscopic clocks below for sufficiently large $P$.

Uniformly at every step under stationarity,
$$
              \mathbb E_0|\Delta-1|^2\le 12/\beta .                 \tag{4}
$$
Indeed $s l^{-1}s=2(s\cdot l)s-l$, the orthogonal reflection about the line of $s$. Thus $|\Delta-1|\le|l-s|+|r-s|$ on $H_x\ne0$. For the six staples $h_j$,
$$
       \sum_j |h_j-s|^2=2(6-|H_x|)
                  \le 2\sum_j(1-x\cdot h_j).
$$
The [face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound) bounds the mean of the last sum including its factor two by $18/\beta$. Isotropy and reflections permute the six directions around the fixed link, so the mean square for each staple restricted to $H_x\ne0$ is at most $3/\beta$. On $H_x=0$ the rotation is one. All statements apply at the instant of a given color update because the preceding color operations preserve the ordinary law.

The entire ordered product on a single diagonal satisfies the same absolute bound, uniformly in its length,
$$
  \mathbb E_0 \left|\prod_{u=1}^{m}\Delta_{t+m-u}^{(u)}-1\right|^2
    =\mathbb E_0|b_{t-1}^{(m)}-b_{t+m-1}^{(0)}|^2\le 12/\beta.
$$
This follows directly from (3), stationarity and the squared chord bound $\mathbb E_0|b_i-1|^2\le3/\beta$ at either endpoint. It does not require independence or summing $m$ errors. It is also a warning about the scale of the estimate. Even two independent draws of small plaquettes would satisfy that same upper bound. It gives no control of the relative change at the scale of the fluctuations. Moreover, the link reading uses many such diagonals. The triangle inequality for the second line of (3) gives at best $\sqrt{12}\,m/\sqrt\beta$ in root mean squared chord distance from the product with all rotations omitted. That estimate gives no useful comparison at $m\asymp D$ with logarithmic coupling.

## 2. Exact propagation on two Wilson cylinders

Consider the [control with two refining circles](WILSON_SHIFT_RECTANGLES.md#5-a-test-with-a-known-answer-and-refining-spatial-circles). Take two independent two-dimensional periodic $SU(2)$ Wilson fields, each with $S$ links on a spatial circle, $S/D\to b>0$ and $\beta=\theta D^2$ for $\theta>0$. Their common time period is $L=PD=2n$. The shift exchanges the circles. Use the same $F$ at $h=1$ as above with the transfer and shift of this model. In particular the slab lengths are $l_j=r_0+2j$, with $N=\lfloor(n-1)/2\rfloor$ and $r_0=n-2N\in\{1,2\}$. The endpoints are $-j,r_0+j$.

Use the update (1) on the spatial links. Now $B=0$, so $r'=r$ even for opposite neighbors. The entire active parity may be processed at once. The update is $x'=l x^{-1}r$ and (3) has no rotations. This is noncommutative propagation, since the second outgoing bond in (2) is conjugated.

Let $U_0$ have the ordinary law, $U_k$ be the state after $k$ sweeps and $A_F(k)=\mathbb E_0[F(U_0)F(U_k)]/\|F\|_0^2$. Then for each fixed $a>0$,
$$
 \boxed{\displaystyle
  \lim_{P,D\to\infty} A_F(\lceil aD\rceil)
        =(1+4\mu a)e^{-4\mu a},\qquad \mu=\frac{3b}{2\theta}.}      \tag{5}
$$
Here $\mu$ is the actual limiting transfer gap of the control. Thus the angular test gives the **full** gap as $a\downarrow0$, just as in the [two-state calculation](WILSON_SHIFT_COLUMNS.md#8-the-factor-one-quarter-is-sharp-in-a-two-state-control). Both lattice spacings vanish in (5).

### One edge on an open strip

With Haar initial spatial links and free final end, use temporal gauge on the open strip. Each spatial edge evolves independently by right multiplication by successive independent bonds of central density proportional to $e^{\beta\Re z}$. The edge at any fixed starting time is Haar and independent of the subsequent bonds. Write $q=\mathbb E\Re z$, so $\mathbb E z=q\,1$. For any original time $s_0$ and updated time $t$ away from the ends, after $k\ge1$ sweeps use $m=2k$ at odd $t$ and $m=2k-1$ at even $t$. This is the last active batch there. Put
$$
   B_0=\{t-m+1,t-m+3,\ldots,t+m-1\},\qquad
   A_0=[t-m,s_0)\cap\mathbb Z\quad(s_0\ge t-m).
$$
If $s_0\ge t-m$, the two group elements $x_{s_0}^{(0)},x_t^{(m)}$ are $x_{t-m}^{(0)}$ multiplied on the right by the ordered products over $A_0,B_0$ respectively. The expected relative product is $q^{|A_0\triangle B_0|}\,1$. To see this, integrate out each bond present on just one side, replacing it or its inverse by $q\,1$. The common bonds then appear in the same order on both sides and cancel in the relative product. **No interchange of noncommuting factors is involved.** For $s_0<t-m$ start at $s_0$ and use the disjoint consecutive interval to $t-m$ followed by $B_0$.

Thus the expected relative product is $q^d\,1$ with
$$
 d=\begin{cases}
    |s_0-t|,& |s_0-t|\ge m,\\
    m+((s_0-t+m)\bmod 2),& |s_0-t|<m .
    \end{cases}                                                     \tag{6}
$$
In particular $|d-\max(|s_0-t|,2k)|\le1$.

The original edge is independent of this relative product because it has an independent Haar left factor. Given the original array, different edges still have independent relative products. Therefore the conditional mean of the updated fundamental character of the ordered spatial holonomy is $q^{Sd}$ times its original value. Indeed multiply the matrix means inside the trace in the original spatial order. For the normalized difference $Y_t=(\psi(X_t^1)-\psi(X_t^2))/\sqrt2$ of the two fundamental characters, where $\psi$ denotes the trace of the winding product, the open-strip pairing is
$$
              \mathbb E Y_{s_0}^{(0)} Y_t^{(m)}=q^{Sd} .           \tag{7}
$$
The original two holonomies are independent Haar, so the initial second moment is one.

### From open strips back to the ring

Let $\lambda=q^S$. By [central convolution and the coefficient bound](WILSON_SHIFT_RECTANGLES.md#convolution-in-area), $\mu_D=-D\log\lambda\to\mu$ and the higher character multipliers of one cylinder are bounded by $\lambda^l$ at degree $l$. In particular after $v$ ticks with $\lambda^v\le1/2$ the one-circle kernel on the full spatial arrays is
$$
  1+\lambda^v\psi(X)\psi(Y)+O(\lambda^{2v})
$$
uniformly in $S$ and the endpoints. The bound follows by summing $(l+1)^2\lambda^{lv}$ over $l\ge2$ since the time-link integration projects onto class functions of the holonomy. The two-circle kernel is the product. The exchange deficit is $2\lambda^L+O(\lambda^{2L})$ and the energy of the first nonconstant mode tends to $\mu$.

In the following discard $j<J=\lceil D C\log P\rceil$ with $C$ a sufficiently large fixed constant depending on $\mu$, say $20/\mu$. For all $J\le j\le N$ the normalized score $g_j$ of [the two-ended sum](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends) satisfies
$$
          g_j=Y_{-j}Y_{r_0+j}+O(P^{-5})                            \tag{8}
$$
uniformly. In fact in $W_j$ the first-order difference of the two kernels divided by the leading denominator two is exactly $\lambda^{l_j}Y_{-j}Y_{r_0+j}$. The unnormalized error is $O(\lambda^{2l_j})$. The mixed density of the two endpoint arrays relative to independent Haar is $1+O(\lambda^{l_j})$, since the remaining arc is at least as long. Thus $\xi_j/\lambda^{2l_j}=1+O(\lambda^{l_j})$. This proves (8), also when evaluated on the updated field.

For $i,j\ge J$ put the original left endpoint at $-i$ and the entire dependence interval of the updated left endpoint at $-j$ into their smallest common time strip. Do the same for $r_0+i$ and $r_0+j$. Formula (3) requires at most $2k$ ticks on either side. The gaps between the strips have lengths at least $2J+r_0-4k$ and $n-4k$ for $k=\lceil aD\rceil$. Integrating the two gaps gives the two normalized transfer kernels on their ends divided by the ordinary partition in Perron units. Therefore the joint law on the strips, for the quantities under discussion, has density $1+O(P^{-5})$ relative to two independent open strips as above. Indeed each gap kernel is uniformly close to one and the partition is $1+O(\lambda^L)$. Temporal gauges can be chosen separately on the two open strips since (1) is equivariant and the readings invariant.

Use (7) on both strips. There is an integer $d_{ij}$ with $|d_{ij}-2\max(|i-j|,2k)|\le2$ such that
$$
 \begin{aligned}
   \mathbb E_0 g_i(U_0)g_j(U_k)&=\lambda^{d_{ij}}+O(P^{-5}),\\
   \mathbb E_0 g_i(U_0)g_j(U_0)&=\lambda^{2|i-j|}+O(P^{-5}).
 \end{aligned}                                                     \tag{9}
$$
The second formula is the same comparison without any updates. The exponent error in the first formula gives a **relative** $O(1/D)$ error in that geometric term, since $\mu_D$ stays bounded. This distinction permits simultaneous growth of $P$ and $D$.

### Summation and removal of the initial indices

Write $F_{\rm tail}$ for the sum from $J$ through $N$. Divide the two double sums from (9) by $ND$. The absolute errors contribute $O(P^{-4})$. The half endpoint weights can be replaced by ones at cost $o(1)$ since each geometric row sums to $O(D)$. For $k/D\to a$ the geometric sum after this normalization tends to
$$
             2\int_0^\infty e^{-2\mu\max(u,2a)}\,du
                   =\frac{(1+4\mu a)e^{-4\mu a}}{\mu}.
$$
Indeed the count of pairs at difference $j>0$ is $2(N-J+1-j)_+$, whose ratio to $N$ tends to two for each fixed $j/D\to u$. Use the integrable geometric envelope from $\mu_D\ge\mu/2$ and the vanishing diagonal term. At zero sweeps the limit is $1/\mu$, so $\|F_{\rm tail}\|_0=O(D\sqrt P)$.

For all $j$, including discarded ones, the ordinary norm of $g_j$ is at most $\sqrt2$ by the agreement identity of [the two-ended construction](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends). Thus $\|F-F_{\rm tail}\|_0=O(D\log P)=o(D\sqrt P)$, and the same holds after the updates by stationarity. Cauchy–Schwarz now allows restoration of the omitted indices in both sums. This proves (5).

## 3. What remains in four dimensions

For the four-dimensional field use (1) in each spatial color of each time parity. The same angular inequality gives
$$
   m_{\rm phys}\ge\frac1{4a}\limsup_P\limsup_D
             \arccos A_F(\lceil aD\rceil)                         \tag{10}
$$
under the [one-shift reconstruction assumptions](WILSON_ONE_SHIFT.md#1-result-and-quantifiers). In particular zero mass requires $A_F\to1$ for **every** fixed $a>0$. The full law of the staggered products (3) now includes the spatial rotations. Even if the rotations were omitted, the independent open-strip bonds and uniform kernel approximations in (7)–(9) have only been justified in the two-dimensional model. In four dimensions a useful bound has to control the response of the paired slab predictions to the jointly transported plaquettes. The one-step price bound (4) does not give it.

~~~sh
python3 -B -W error scripts/check_wilson_shift_rays.py | diff -u data/wilson_shift_rays.json -
~~~

The diagnostics check the ordered products against direct sweeps, invariance of the four-dimensional action, and finite angular and summation calculations for the two-dimensional control. They do not verify a continuum field construction or a four-dimensional loss bound.
