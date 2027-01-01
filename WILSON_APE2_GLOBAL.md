# A global bound for one reversed APE2 target

24 December 2026 AST · Proof for review · [Route E question](mass_gap_swarm_20261221/route_e_redteam/AUDIT_OPENAI_TUBE_POWER_AND_WAVE28D.md) · [Local Hessian](WILSON_APE2_FLIP.md) · [Rational verifier](scripts/wilson_ape2_global.py) · [Witness](data/wilson_ape2_global_witness.json.gz) · [Record](data/wilson_ape2_global.json)

## 1. Statement

Use the four-dimensional $SU(2)$ Wilson action $E=\sum_p (1-\Re U_p)$, one term per fine square. The fine periods are twice the coarse periods. Fix a coarse link $e$ in direction 1. Assume the longitudinal **coarse** period is at least two and the three transverse ones are at least three. For the seven-path APE2 map with weight $1/4$ write
$$
 S=U_{11},\qquad O_j=U_{j11(-j)},\qquad
 v=\tfrac16\sum_j O_j,\qquad M=\tfrac25 S+\tfrac35 v=mB,
 \qquad m=|M|
$$
at this link, with $j$ running over the six signed transverse directions. Use the rotated and translated rule at every other coarse link. The products start at the associated retained vertex. Identify quaternions with real four-vectors. Use any unit $B$ when $m=0$, consistently taking the inverse on reversal.

Put $p_f=1-\Re B_f$. The following is a **global** estimate for every field. For $0<\alpha\le161/40=4.025$,
$$
 E+\alpha\sum_{f\ne e}p_f
     \ \ge\ \frac{1001}{1000}\,\alpha p_e .                         \tag{1}
$$
The proof gives strict inequality for $p_e>0$. Only a finite set of terms on the left, specified below, is needed. Consequently the action with $V_e=-1$ and all other targets $+1$ satisfies
$$
 \boxed{\quad A_\alpha^{\mathrm{flip}}-2\alpha
        \ \ge\ \frac1{2001}\left(E+\alpha\sum_f p_f\right).\quad}       \tag{2}
$$
Indeed $X\ge(1001/1000)Y$ implies $X-Y\ge(X+Y)/2001$. In particular the exact minimum at penalty four is eight. The minimizers are the identity modulo fine gauge transformations constant on the retained sites. Equality with the minimum forces all plaquettes and coarse doubles to be the identity, since flatness makes all seven transports identical. This kills the four period holonomies and makes the parallel gauge constant on the retained grid. The converse is immediate.

It suffices to prove (1) at $\alpha=161/40$ by dividing by $\alpha$. The result also holds on the unwrapped grid. The argument controls this particular classical pin defect. It leaves other targets, general finite-temperature conditional estimates, the large-volume quantum gap and continuum construction open.

## 2. Projection and cost accounting

Let $d=|B_e-1|$, and assume $d>0$. Write $r=1-m_e$. The certificate covers $0<d\le2$, $0\le r\le1$ by 24 closed rectangles. Two choices of unit vector $g$ and denominator $D$ are useful, with $x=d^2/D^2$.

| Range | $g$ | $D$ | $x$ | $\langle g,B_e\rangle/D$ |
|---|---|---|---|---|
| $d\le9/5$ | $(B_e-1)/d$ | $d$ | $1$ | $1/2$ |
| $d\ge9/5$ | $-1$ | $2$ | $d^2/4$ | $x-1/2$ |

On a rectangle let $L\le D\le H$, $r_0\le r\le r_1$ and $x_0\le x\le x_1$ be the corresponding ranges. Both choices give $\langle g,1\rangle/D=-1/2$.

On the covering grid average over signed transverse permutations and reflection of the first coordinate about the midpoint of $e$. When reflecting longitudinally also reverse the **whole** path. This gives 96 operations fixing the directed root, permuting the six offsets and fixing the straight path. Apply these operations to paths and cells **before** reducing modulo periods. No rotational symmetry of the field or equality of the periods is assumed.

* For an oriented path $P$ between retained vertices use the scalar $Q_P=\mathbb E\langle g,U_P\rangle/D$ over the operations. Empty paths have value $-1/2$. Write $s,q,j_*$ for the coordinates of the straight path, one offset, and the double displaced along an ordered pair of perpendicular transverse steps with its connector retraced at the far end.
* For a cell orbit $h$, put $G_h=\mathbb E|1-W_h|^2/D^2$, where $W$ is the plaquette or the normalized coarse link. A pin orbit used as a cost always excludes $e$. Reversal and change of the starting corner preserve the squared chord.

The set of cost orbits is the union used in §§3–5. Take all their distinct physical images as the local set on the left of (1). Each lift in one orbit occurs equally often in the average. For each orbit let $N_h$ count its distinct lifts on the covering grid. Let $n_h$ bound the total number of lifts from the **union** mapping onto any one of its physical images. Define
$$
  c_h=\frac{N_h}{n_h}
          \begin{cases}1/\alpha&\text{fine square},\\1&\text{pin}.\end{cases}
$$
Then $\sum_h c_hG_h$ is at most $2/(\alpha D^2)$ times the local left side. For a given physical image with $t$ preimages each of the $t$ terms receives weight at most $1/t$.

The checker uses twice the center relative to the midpoint of $e$ and the unoriented direction set. Every such coordinate lies in $[-6,6]$, and folding is modulo $4L_i^{\rm coarse}$, so period four represents all larger periods. It tests all $3\cdot2^3$ choices, including mixed ones. Among 38 face and four pin orbits only three require a factor two. None folds onto the reversed pin.

Contradict (1) by supposing that the local left side is at most $(1+\epsilon)\alpha p_e$, $\epsilon=1/1000$. Then
$$
                  \sum_h c_h G_h-(1+\epsilon)x\le0 .              \tag{3}
$$
In particular each $G_h\le(1+\epsilon)/c_h$. The total local plaquette action is at most $2(1+\epsilon)\alpha<8.06$.

## 3. Control of normalization

For a pin $f$ used in the proof, take the 12 fine squares joining the straight double to its six offsets. All are included even when some offsets are left out of a path move. Let $C_f$ be the sum of their $G_h$ values with multiplicities. At each actual pin the 12 are distinct. Put $Z=1-\langle S,M_e\rangle$ at the root and define $Z_f$ in the same fashion elsewhere.

The intermediate unit path $T$ after one square satisfies
$$
 (1-\langle S,T\rangle)+(1-\langle T,O_j\rangle)
   \ge 2-|S+O_j|.
$$
Average first over the directions, then the operations. The mean $\langle S,O_j\rangle$ is $1-5\mathbb E Z_f/3$. Concavity of square root gives
$$
  2-D^2 C_f/12\ \le\ \sqrt{4-(10/3)\mathbb E Z_f}.
$$
The left side is positive by the local action bound. Squaring and using $1-m_f\le Z_f$ gives
$$
  \frac{\mathbb E(1-m_f)}{D}
      \le H\left(\frac{C_f}{10}-\frac{L^2 C_f^2}{480}\right)=:R_f,
  \qquad r\le Z\le H R_e .                                       \tag{4}
$$
For the first inequality use $D(C_f/10-D^2C_f^2/480)$ before substituting the endpoints. For the root use the bound on $Z$ itself. This estimates the price of normalization without dividing by $m_f$.

The exact root relation is
$$
       (2s+3q)/5=(1-r)(x-1/2).                                   \tag{5}
$$
For the first projection keep the lower bound with $x=1$. For the second use the two lower affine bounds $(1-r)(u-1/2)+(x-u)(1-t)$ for $(t,u)=(r_1,x_0),(r_0,x_1)$. The differences from the product are $(t-r)(x-u)\ge0$. In the second projection we also have
$$
  (1-r_1)\,[1-2s-2(1+k)(1-x)]\le (1+1/k)(Z-r)
                         \qquad (k=1,2,4,8,16).                  \tag{6}
$$
Indeed $1-2s=|S+1|^2/2$, $|B_e+1|^2/2=2(1-x)$ and $Z-r=(1-r)|S-B_e|^2/2$. Split $S+1$ through $B_e$ and apply weighted Cauchy.

## 4. Moving a path

A move compares a parent $P$ with a unit path or product $Y$. A square move replaces two, three or four consecutive sides of an oriented square by the opposite route. A pin move inserts the normalized $B_f$ at the beginning or end, using the directed orientation of $f$. In either case
$$
             \mathbb E|Y-U_P|^2=D^2G_h .
$$
Multiplication on either side by unit quaternions is an isometry. Longitudinal reflection can exchange insertion at the beginning with insertion at the end. The identity persists in every image.

For $y=\mathbb E\langle g,Y\rangle/D$ and real $a,b$, with $b=0$ required if $L=0$, one has
$$
 (a+b)y+(b-a)Q_P\ \le\
 \frac12+\frac{2b^2}{L^2}+\frac{a^2-b^2}{2}G_h .                 \tag{7}
$$
The middle term is omitted for $L=0$. Apply $\langle g,z\rangle\le(1+|z|^2)/2$ to $z=[a(Y-U_P)+b(Y+U_P)]/D$. The difference and sum are orthogonal. This is where signed path information survives the comparison.

For a pin move let $\bar Q$ be the weighted child coordinate after inserting the unnormalized average, optionally replacing specified offsets by the straight double. Each replaced offset charges its two strip squares, with repetitions. Then
$$
          |y-\bar Q|\le R_f+\tfrac1{10}\sum_{\rm replaced}\sqrt{G_h}.  \tag{8}
$$
The loss on replacing $B_f$ by $M_f$ is exactly $1-m_f$ before projection and rescaling. The strip bound is the triangle inequality followed by Cauchy. In (7) substitute $\bar Q$ for $y$ and add $|a+b|$ times (8) to the right. For a square move the single child is exact. Immediate backtracks are erased. All 509 square moves and 39 pin insertions are checked from their concrete signed step lists.

For $L>0$ one has $|Q_P|\le1/L$. When $L=0$ a crude bound independent of $d$ suffices. The assumed local action bound makes each individual square chord divided by $D$ less than three and each priced pin chord divided by $D$ less than two. In a pin insertion the straight path differs from $M_f$ by at most $0.6\cdot 6D$, and $|B_f-S|\le2|M_f-S|$. Even selecting a single offset adds at most $6D$. Thus a square move costs at most three in scalar difference and an edge to any one actual pin child costs at most $2+7.2+6<16$. The graph with these lengths connects every node to an empty path within length 72. The checker uses $|Q_P|\le200$.


## 5. An estimate using the exchange of two offsets

This step supplies additional curvature cost when the six offsets nearly cancel. For signed transverse steps $j,k$ on distinct axes let $X_{jk}$ be the transport along $j,k,1,1,-k,-j$. Use the uniform distribution on ordered pairs. Simultaneous reflection and reversal fix this shape, so the resulting averages agree with the preceding path coordinates. Write $G_1$ for a longitudinal square joining $O_j$ to $X_{jk}$, and $G_2$ for a transverse square joining $X_{jk}$ to $X_{kj}$ at one end of the connectors. The two squares in each comparison have the same orbit.

For either pair of paths $A,B$ and the appropriate $G_i$, the intermediate unit path and square-root concavity as in §3 give
$$
       2-D^2G_i\ \le\ \sqrt{4-\mathbb E|A-B|^2}.
$$
For $G_1,G_2$ the orbit sizes are 48 and 24, without folding, so $D^2G_i\le 2\cdot8.06/24<2$. Thus the squared distance is at most $4D^2G_i-D^4 G_i^2$.

Use the Hilbert space of quaternion-valued functions of the pair with its mean inner product. Define
$$
 u_0=\mathbb E|O_j-O_k|^2/(4D^2),\qquad
 u_1=\mathbb E|X_{jk}-X_{kj}|^2/(4D^2).
$$
The sum of squared differences over all 15 unordered pairs of offsets is $6\sum_j |O_j-v|^2$. The three opposite pairs contribute at most $2\sum_j |O_j-v|^2$. Dividing the remaining lower bound by 12 gives $\mathbb E|O_j-O_k|^2\ge2(1-|v|^2)$. Expanding $v=(5M_e-2S)/3$ now gives
$$
 u_0\ge\frac{50r-25r^2-20Z}{18D^2}
     \ge\frac{(50-25(r_0+r_1))r+25r_0r_1-20Z}{18H^2}=:w,\qquad
 u_1\le G_2-L^2G_2^2/4=:w_1 .                                  \tag{9}
$$
Here the first numerator is nonnegative, and the chord of $r^2$ majorizes $r^2$ on the interval.

Split the functions $O_j$ and $X_{jk}$ into their odd and even parts under pair exchange. The odd parts have squared norms $D^2 u_0,D^2 u_1$. In the even parts remove the projections $Dq\,g,Dj_*\,g$ on the constant unit vector $g$. The squared norms left are $1-D^2(u_0+q^2)$ and $1-D^2(u_1+j_*^2)$. Bound the odd inner product by weighted Cauchy with weights $\kappa,\kappa^{-1}$, the even remainder with $\lambda,\lambda^{-1}$, keeping the projected inner product exactly. Compare to
$$
 \mathbb E\langle O_j,X_{jk}\rangle
                     \ge 1-2D^2G_1+\tfrac12 D^4 G_1^2 .
$$
For $0<\kappa\le\lambda$ this yields
$$
 (\lambda-\kappa)w+(\lambda^{-1}-\kappa^{-1})w_1+
       \frac{(\lambda q-j_*)^2}{\lambda}
   \le 4G_1-L^2G_1^2+\frac{(\lambda-1)^2}{\lambda L^2}.           \tag{10}
$$
Before weakening, the inequality uses $u_0,u_1,D$ in place of $w,w_1,L$. The first two coefficients have opposite signs in the required order. For $L=0$ take $\lambda=1$ and omit the last term. No small-field expansion has been used.

## 6. Closing the finite inequalities

The [compressed witness](data/wilson_ape2_global_witness.json.gz) contains the moves and one record per rectangle. Each move gives the start, signed steps, move length and position. A pin insertion uses length one as a flag and specifies its direction and omitted offsets. In a prepend move the start is the new starting point. A child with weight four is the straight double, increased by one for each omitted offset. All other included children have weight one. The total weight is ten.

The [standard-library checker](scripts/wilson_ape2_global.py) reconstructs the indexed inequalities (4)–(10). Each positive square in a nonpositive row is replaced by a tangent $z^2\ge 2t z-t^2$. In particular use an upper affine bound for $Z$ everywhere it is eliminated. For $u_h>0$ take $\sqrt{G_h}\le(G_h+u_h^2)/(2u_h)$. The chosen tangent points for $G_h$ are $u_h^2$, and those for a strip sum are the corresponding sums. The $a,b,\lambda,\kappa$, the $u_h$ and the points for $q,j_*$ are integers divided by $10^8$. This gives affine rows $F_i\le0$. Each dual multiplier $b_i$ is a nonnegative integer divided by $10^{16}$. Form
$$
              T=\sum_h c_hG_h-(1+\epsilon)x+\sum_i b_i F_i.
$$
By (3), $T$ must be nonpositive. The checker bounds this affine expression **below** by taking the lower or upper endpoint of each variable according to the coefficient sign. This charges every residual coefficient, including those that would be zero in an ideal numerical dual. The smallest lower bound over the 24 rectangles is at least $1684531/10^9>0$. The rectangles are checked to cover the full parameter set. This contradiction proves (1).

Run the following in the repository root.

~~~sh
python3 -I -S -B scripts/wilson_ape2_global.py
~~~

The [search code](scripts/wilson_ape2_global_search.py) can rediscover supporting planes and multipliers on the fixed move list with CVXPY, Clarabel and SciPy. Numerical optimization is unnecessary for verification. The exact replay certifies the finite rational part. The group and geometric derivation above is a mathematical proof for independent review.

## 7. Separated targets

The local support is inside the box of radius three in fine maximum distance around the midpoint of the flipped link, measured on the **cell centers**. This follows also from the checked doubled-coordinate bound of six. Thus (2) extends to a set $F$ of reversed targets with pairwise periodic midpoint distances strictly greater than six in fine maximum norm, provided each direction satisfies the period requirements. Replace $2\alpha$ by $2\alpha|F|$. Indeed the local sets are disjoint, and none prices another reversed target. Sum (1) and retain the unused nonnegative terms. The same proof works whenever these two disjointness conditions can be checked more directly.

For comparison the [sym27 patch](WILSON_SYM27_FLIP_ARRAY.md) goes in the opposite direction for a different blocking rule and penalty. The present proof uses the seven-path weights in both (5) and (8). There is no automatic extension to a different map, a dense set of defects or arbitrarily short transverse periods.

## 8. Formal scope

[WilsonApeGlobal.lean](UnifiedTheory/Audit/WilsonApeGlobal.lean) contains 20 checked lemmas on the real inner product inequalities, support and exchange estimates, affine elimination, action margin and rational comparison for the [response](WILSON_APE2_RESPONSE.md). The [axiom audit](scripts/CheckWilsonApeGlobal.lean) reports only propext, Classical.choice and Quot.sound. The lattice paths, reduction to the inequalities, finite enumeration and asymptotic analysis are separate from the Lean development.
