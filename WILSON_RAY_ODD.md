# An infrared test using just the odd half-period heat trace

31 December 2026 · Conditional result for review · [Many insertions](WILSON_SHIFT_INFRARED.md) · [Column squares](WILSON_RAY_INFRARED.md) · [Momentum labels](WILSON_RAY_VOLUME.md) · [Checks](scripts/check_wilson_ray_odd.py) · [Record](data/wilson_ray_odd.json)

The [staggered argument](WILSON_RAY_STAGGER.md) uses the cancellation here to strengthen $3/(2\alpha)$ to $3/\alpha$ under the additional transverse invariance and repeated-letter inputs stated there.

## 1. A single trace and no earlier pressure assumption

Use the same defining isotropic $SU(2)$ Wilson cubes, accepted hierarchy, separated smeared primary words, ordinary-to-selected passage, mesh order and hypotheses as in [the many-insertion argument §§1–4](WILSON_SHIFT_INFRARED.md). Keep the actual coefficient at each retained pair throughout. The physical side is $P$ divisible by four, the lattice has $D$ ticks per physical unit and $L=PD$. Work in Perron units on an axial cut. In this note $Q^u$ means the transfer raised to $uD$ **ticks**, so $u$ is physical, with positive spectral powers if necessary. Omit the zero-transfer space using the free end padding of the insertions.

Let $V$ translate half a period along the first spatial axis. In a joint eigenbasis write $Q^u_{ii}=e^{-u E_i}$, $V_{ii}=\epsilon_i=\pm1$. Set
$$
 z(u)=\operatorname{Tr}Q^u,\quad
 z_-(u)=\operatorname{Tr}\big((1-V)Q^u/2\big)
       =\sum_{\epsilon_i=-1}e^{-u E_i},\qquad
 p_j=e^{-P E_j}/z(P).
$$
Thus the odd trace sums **all** momenta with odd first label. It is the half-difference of two partition functions in Perron units.

Let $m$ be the selected physical mass. For every fixed dyadic $k\ge2$, $b>km$ and $\delta>0$, for all sufficiently large retained periods and then sufficiently late full meshes, uniformly for $0<s\le C\log P$ with any fixed $C$,
$$
       \boxed{\displaystyle
          z_-(s)\ \ge\ c_{k,b,\delta,C}\,P^{3k/2-\delta} e^{-s b}.} \tag{1}
$$
Use positive trace-class clocks, for example integral $sD\ge1$. In particular:

* If $s\sim\alpha\log P$, $\alpha>0$, a polynomial upper bound on $z_-(s)$ at arbitrarily large retained periods and then arbitrarily late meshes there would give $m\ge3/(2\alpha)$.
* If $m=0$, the odd trace at every such clock grows faster than every fixed power of $P$ in the ordered sense.
* One can test the unnormalized difference $Z_-(s)$ of the two raw partitions divided by two. A polynomial upper bound on $Z_-(s)^2/Z_-(2s)$ suffices since that ratio is $z_-(s)^2/z_-(2s)\ge z_-(s)$. This avoids the vacuum subtraction.

For the first assertion, if $m<m'<3/(2\alpha)$, use $b=km'$ in (1) and then increase the **fixed** power of two until the exponent beats the proposed polynomial. The same choice with arbitrary target degree proves the second assertion. A bound on the odd trace at an earlier clock implies the corresponding bound at a later one by monotonicity.

Equation (1) has no hypothesis on $z(P/3)$, $z(P-s)$ or the number of thermally occupied initial states. The price is a factor two in the exponent and the use of all odd sectors. The [individual-sector result](WILSON_RAY_VOLUME.md) gives a more favorable exponent under its extra assumptions. No polynomial Wilson upper bound at the logarithmic clock has been proved here.

## 2. The input from separated products

Choose
$$
                    m<a_0,\qquad k a_0<a<b .
$$
Apply [the separated-product and Gram estimates](WILSON_SHIFT_INFRARED.md#3-a-large-trace-at-a-fixed-delay). Recall precisely the inputs. There is a family of $k$-tuples $\mathbf x$ of spatial centers of cardinality $\le C_k P^{3k}$. Each tuple gives a product insertion $F_{\mathbf x}$ in a common time slab of fixed physical width $w$, with strict end margins. In the first spatial coordinate the $k$ centers lie between $J$ and $(3k-1)J$ with separations at least $2J$, for $J=\lfloor P/(8k)\rfloor$. The marks have bounded physical radius. They include a difference of order $d=4k$ of step one physical unit in each axis applied to a fixed smeared template, with the prescribed reflections of the slots. Write
$$
 v_{\mathbf x}(i,j)=\sqrt{p_j}\, e^{wE_j}(F_{\mathbf x})_{ij},\qquad
 L_{\mathbf x}(t)=\sum_{ij}|v_{\mathbf x}(i,j)|^2 e^{-t(E_i-E_j)}.
$$
For any large fixed even physical delay $t$ we may use the family there, removing a small fixed fraction of unfavorable locations in the other axes as in that proof. Its properties are
$$
 \begin{aligned}
   \sum_{\mathbf x} L_{\mathbf x}(t)&\ge c_0 P^{3k}e^{-ka_0t},\\
   \sum_{\mathbf x} L_{\mathbf x}(0)&\le C_0 P^{3k},\\
   \sum_{\mathbf x}\|\Pi v_{\mathbf x}\|^2
                    &\le C_t\operatorname{rank}\Pi .
 \end{aligned}                                                       \tag{2}
$$
Here $c_0,C_0>0$ are independent of the delay, the last bound is for any finite rank projection on the space of matrix entries, and the ordered thresholds may depend on $t$. The first line uses spatial reflection positivity and a nonzero reflected signal below $a_0$. The second uses compact groups of insertions separated in one axis. The third follows by summing the absolute Gram bound in the $3k$-dimensional grid within finitely many classes. This use of the earlier result is before any restriction to a low-rank thermal ensemble.

Put $u=2w+t$. A further consequence for **any** fixed even integer $q\ge4$ and sufficiently large $P$ is
$$
                \|F_{\mathbf x}Q^{P/q-w}\|_{\rm op}
                           \le C_q z(P)^{1/q}.                      \tag{3}
$$
Indeed the $q$-th power of the Schatten $q$-norm is at most $\operatorname{Tr}[(F_{\mathbf x}^* F_{\mathbf x})^{q/2} Q^{P-qw}]$ by [the trace interpolation inequality](WILSON_SHIFT_INFRARED.md#2-a-finite-estimate-for-several-groups). Divide by $z(P)$. In the first spatial direction the $k$ groups remain macroscopically separated. Each group consists of a fixed compact pattern of $q$ time copies with separated supports by the end margins. Thus the cited compact-group bound applies with constants depending on fixed $q$. Only the norm uses a fractional clock.

## 3. Terminal parity by common translations

The key distinction is between a projection on the terminal state and one on a momentum **difference**. For each good tuple write $F=F_{\mathbf x}$ and $F^H=V F V$. Set
$$
      B=F^* Q^t F^H,\qquad b_j=e^{uE_j} B_{jj}.
$$
Then
$$
          \sum_j p_j\epsilon_j b_j
             =\sum_{ij}\epsilon_i |v_{\mathbf x}(i,j)|^2
                                      e^{-t(E_i-E_j)} .              \tag{4}
$$
The source sign cancels the second sign in $VFV$. We will show $\sum_j p_j |b_j|^2=O_t(1/P)$ uniformly in the tuple.

Let $T_z$ translate by $z$ physical units in spatial axis one, $M=\lfloor J/4\rfloor$, and set
$$
          B_z=T_z B T_z^*,\qquad \bar B=M^{-1}\sum_{z=0}^{M-1}B_z .
$$
Choose the basis diagonal in all translations. **Every diagonal entry of $\bar B$ equals the original one.** Taking the diagonal part of a Hilbert–Schmidt square gives
$$
  \sum_j p_j |b_j|^2
    \le z(P)^{-1}\operatorname{Tr}
       [\bar B^* Q^1\bar B Q^{P-2u-1}].                             \tag{5}
$$
Indeed the diagonal weight is $e^{-(P-2u)E_j}$, and all off-diagonal terms are nonnegative before expanding the average. The short free gap of one physical unit keeps the two copies at fixed time separation.

Expand the average on the right. For $v=|z-z'|$ each normalized mixed trace satisfies
$$
   \frac{|\operatorname{Tr}(B_z^* Q^1 B_{z'} Q^{P-2u-1})|}{z(P)}
                       \le C_t(1+v)^{-d}.                          \tag{6}
$$
Here is why no diagonal clock is needed. In one copy the $2k$ centers have first coordinates $x_i$ and $x_i+P/2$, up to a common shift. Distinct centers are separated by at least a fixed multiple of $J$, at least $2J$ before bounded offsets. The translated copy differs by $v<J/4$. If $v$ is bounded, merge corresponding centers into compact groups, still mutually separated by order $P$. The copies at coincident spatial centers are strictly separated in time. Apply the compact-group bound as in (3), uniformly over any fixed finite range of $v$.

For $v$ larger than a fixed threshold the $4k$ words have distinct first-axis projections separated by at least $v-O(1)$. Keep the first-axis $d$-th difference in one chosen word and expand all other differences. Use the [ordinary axial complex-gap estimate](WILSON_PAIR_MULTIPLICITY.md#2-the-actual-mesh-order-and-the-local-operator-bound) in axis one. The separate letters of each monomial have their fixed internal gaps there. A disc of radius $c v$ for the common displacement of the chosen word around every real difference step preserves positive exterior gaps. The normalized analytic traces are uniformly bounded on it. Cauchy's derivative estimate and integration over the $d$ steps give (6). This uses only the fixed template norm estimates and powers of the original axial transfer, with total length $P$. The terms are all **unshifted ordinary** traces after writing $F^H$ as a translation of the word. There is no twist left in (5).

Summing (6) costs $O_t(M)/M^2$ since $d>1$. This proves the claim following (4). The same cancellation estimate in (4) holds with any additional factor of modulus at most one depending on the source $j$, by Cauchy–Schwarz. It is the common translation of the whole product before taking a square that separates the duplicate positions. This argument provides the required small error for parity. It would not give a summable error on an entire $3k$-dimensional Gram grid.

## 4. The energy and dimension balance

Take $t$ sufficiently large and fixed that $C_0 e^{-at}$ is smaller than $(c_0/8)e^{-ka_0t}$. Apply (4)–(6) first to the **untruncated** delayed sum in (2). The cost of the signed part is $O_t(P^{3k-1/2})$. Next discard $E_i-E_j\ge a$ at cost bounded by the zero-delay sum times $e^{-at}$. This leaves
$$
  \sum_{\mathbf x}\sum_{\substack{\epsilon_i=-1\\ E_i-E_j<a}}
     |v_{\mathbf x}(i,j)|^2 e^{-t(E_i-E_j)}
                       \ge c P^{3k}.                              \tag{7}
$$
We need to control even very large negative energy differences. A bound on the count of small absolute terminal energies would not by itself do this.

Write $Z=z(P)\ge1$, $Y=z_-(s)$, $\theta=1-2/q$ for a fixed even $q$ to be chosen. Split at the dimensionless threshold
$$
             h=\max(0,\ (3k/2)\log P-\log Z).
$$
Use low sources $PE_j<h$ and high sources $PE_j\ge h$. The strict inequality makes the low part empty if $h=0$.

**Low sources.** There are at most $Z e^h$ of them since each has $p_j\ge e^{-h}/Z$. If this part is nonempty, $Ze^h=P^{3k/2}$. Each allowed terminal energy is below $a+h/P<b$ for large $P$. At most $Y e^{sb}$ odd terminals are available. On this set $e^{-t(E_i-E_j)}\le e^{th/P}\le 2$ eventually. Apply the last line of (2) to projection onto the resulting pairs of indices. The contribution to (7) from low sources, summed over all tuples, is at most
$$
                         2 C_t P^{3k/2}Y e^{sb}.                    \tag{8}
$$

**High sources.** For each tuple let $M_F=FQ^{P/q-w}$. The summand on the left of (7) is exactly
$$
            Z^{-1}|(M_F)_{ij}|^2
                       e^{-(\theta P-t)E_j}e^{-tE_i}.
$$
Since $E_i<E_j+a$, on the high set the two exponential factors have product at most
$$
            e^{sa} e^{-s E_i}\exp[-(\theta-(s+t)/P)h].
$$
For each fixed terminal row $i$, the sum over $j$ of $|(M_F)_{ij}|^2$ is at most $\|M_F\|_{\rm op}^2\le C_q^2 Z^{2/q}$. Thus after summing over all tuples the high contribution is at most
$$
 \begin{aligned}
    C'_q P^{3k} Y e^{sa}(Ze^h)^{-\theta} e^{(s+t)h/P}
           &\le 2C'_q P^{3k-(3k/2)\theta}Y e^{sa} .                 \tag{9}
 \end{aligned}
$$
Here $Ze^h\ge P^{3k/2}$ in both cases, $0\le h\le(3k/2)\log P$ and $s\le C\log P$. No division by a small thermal probability was made on this set.

Choose $q$ so large that $3k/q<\delta$. Equations (7)–(9) give (1). The proof is uniform over the allowed choices of $s$ at the same indices. In particular it yields an obstruction even if an arbitrarily large number of even states is invisible to the odd trace.

## 5. Scope

The [one-shift test](WILSON_ONE_SHIFT.md) asks for exponential suppression of a relative deficit on the long cube. Here one can instead try to prove a polynomial upper bound on the *absolute* odd trace at a logarithmic clock. This trades an exponential rate for a count at a shorter time. The latter estimate on the actual Wilson field remains open. The proof is specific to the stated hierarchy and does not establish the construction inputs for general gauge groups.

~~~sh
python3 -B -W error scripts/check_wilson_ray_odd.py | diff -u data/wilson_ray_odd.json -
~~~

The checks cover the sign insertion, common-translation averaging, the second-moment bound, the weighted row cutoff and the exponents. They do not certify the field-theoretic inputs or the missing upper bound.
