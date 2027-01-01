# A pressure estimate for repeated nonlinear Wilson blocking

22 December 2026 · Research proof for review · [The open cube](WILSON_CUBE_COULOMB.md) · [Deterministic action estimate](WILSON_SYM27_ACTION.md) · [Flat symbol](WILSON_SYM27_STIFFNESS.md) · [Gemini Route D](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE13_MULTISCALE_INDUCTION_I1_I2.md)

## 1. Two estimates

Use the ordinary periodic $n^4$ four-dimensional $SU(2)$ Wilson measure at bare coefficient $b$ with face price $d_p=1-\tfrac12\operatorname{Tr}U_p$. Use the polar map $B$ of the companion notes with the straight product at a zero average. Write $U_j=B^j U$ and $\ell=\log(2+b)$. There are absolute $a,c,C>0$ for all sufficiently large $b$ with the following properties. For simplicity let $n$ be a power of two and require $n\ge C 2^k$ for the largest blocking depth used. The constants are existential.

1. At any $j\le k$ with $L=2^j$ and $L^4\ell^5\le a b$, every set $F$ of distinct level-$j$ faces satisfies
$$
 \boxed{\displaystyle
       \log\mathbb E_b \exp\left(c b\sum_{P\in F} d_P(U_j)\right)
                     \le C |F| L^3 \ell .}                            \tag{1}
$$
2. Fix $0<\delta\le2$. There are $a_\delta,c_\delta>0$ such that, for any specified level-$k$ sites $\Gamma$,
$$
 \boxed{\displaystyle
  16^k\le a_\delta b^{5/4}/\ell^{9/4}
 \quad\Longrightarrow\quad
 \Pr_b(\forall v\in\Gamma,\ \max_{P\ {\rm based\ at}\ v} d_P(U_k)\ge\delta)
              \le e^{-c_\delta b|\Gamma|}.}                           \tag{2}
$$
This improves the $16^k=O(b)$ range in [§5 of the action estimate](WILSON_SYM27_ACTION.md#5-a-growing-range-of-simultaneous-defect-estimates) on dyadic tori. The main step is to estimate the actual nonlinear polar map on an open cube under a restricted Wilson integral. The bulk normalizations cancel. Reflection on the original measure then converts a cost for the walls into a bound for arbitrary marked sets. There is no assumption of reflection positivity or a Wilson density for the blocked law.

## 2. Lipschitz control on small orbits

Use a fine open cube with side in steps $m\asymp M 2^j$, where $M$ is a sufficiently large fixed constant. Place one target coarse face well inside it. Choose successively smaller open cubes containing all dependencies of the target, with a fixed fine collar at each doubling as in [§4 of the action estimate](WILSON_SYM27_ACTION.md#4-summing-the-nonlinear-error-without-a-loss-per-step). One may choose cubes first for the sites carrying the six positive faces as in that proof and take the link cubes inside them. More explicitly, for a coarse link cube $[a,a+s]^4$ (componentwise notation) take a parent link cube $[2a-h',2a+2s+h']^4$ with fixed sufficiently large $h'$. For a link cube of $s$ steps use the inner site cube of $s$ sites, omitting the top plane in every coordinate. These inner site cubes obey precisely the collar condition after increasing $h'$. All faces, even boundary faces, of the next link cube have their fine dependencies in the preceding inner site cube. The uniform bound for total action on each entire link cube follows by (1) of the action estimate applied to its full set of sites in the next step, using the preceding inner site cube. At level zero use the full original open cube. Thus all relevant cubes have total action $O(r^2)$ for initial $A\in\mathcal D_r$ of [the open cube calculation](WILSON_CUBE_COULOMB.md). Here and below the various fixed collars can be absorbed into $M$.

Put $q=\log(2m)$ and take $r=r_*/q^2$ with $r_*$ an absolute sufficiently small constant. The claim is
$$
 \left|\frac{d}{dt}\bigg|_{t=0}\operatorname{Im}
       (B^j e^{A+t\eta})_P\right|
           \le C\|d\eta\|_2,\qquad \eta\in\ker D^*.                   \tag{3}
$$
The initial frame at the doubled base point is used throughout the definition of the left side. Replacing the orientation by its reflection, with the paths reflected too, preserves the estimate.

At each level use a Coulomb representative on the current link cube. By (1) of the cube calculation its log $X$ satisfies $\|X\|_4+\|dX\|_2\le C r$. Representatives for a varying field can be taken smoothly locally by invertibility on the rooted group. Denote the log variation in the current slice by $Y$ and $t_0=\|dY\|_2$. By (3) of the cube calculation $\|Y\|_4\le C t_0$.

First block without a gauge change. Write $Z=\log B(e^X)$ and $W$ for its variation on the next cube. All path averages are close to identity. Smoothness on a fixed stencil and bounded overlap give
$$
 \|Z\|_4\le C r,\quad \|W\|_4\le C t_0,\quad
                 \|dW\|_2\le (1+C r)t_0.                            \tag{4}
$$
For the last estimate the linearized curl is $R dY$ by [the flat calculation, §5](WILSON_SYM27_STIFFNESS.md#5-a-local-inequality-on-arbitrary-fine-face-fields). Extend the input faces by zero. The collar ensures equality on the required outputs and the operator has norm at most one. The nonlinear derivative error on each face is bounded by $C$ times the local sum of $|X|$ times the local sum of $|Y|$, giving $C r t_0$ by Hölder.

Next change frame to the next Coulomb representative $X'$, temporarily holding that gauge fixed in the variation. Write $W_1$ for the resulting log variation. Smooth inversion of the exponential on the two small charts and bi-invariance give $\|W_1\|_4\le C t_0$. The derivative of the whole quaternion face product transforms by a fixed isometry. Its difference from the additive curl derivative has norm at most $C\|Z\|_4\|W\|_4$ in the first frame and $C\|X'\|_4\|W_1\|_4$ in the second. Hence $\|dW_1\|_2\le(1+C r)t_0$.

Finally restore the derivative of the gauge. Write $Y'=W_1+L_{X'}h$ with $D^*Y'=0$ and $h$ zero at one root, using the notation of the cube calculation. Write $t_1=\|dY'\|_2$. We have
$$
 \|Dh\|_4\le C(t_0+t_1)+C r\|h\|_\infty,\qquad
 \|h\|_\infty\le Cq\|Dh\|_4 .
$$
The first bound follows by subtracting $Y'-W_1$ and using $\|Y'\|_4\le C t_1$. The second uses the rooted condition and (3) of the cube calculation. Absorb the last term to get $\|h\|_\infty\le Cq(t_0+t_1)$. Under this additional variation the derivative of face products changes by commutators with $h$ at their base points, of combined norm at most $C r\|h\|_\infty$. Comparing the face derivative again with $dY'$ gives
$$
 t_1\le(1+C r)t_0+C r t_1+C r q(t_0+t_1)
                     \qquad
 \Longrightarrow\quad t_1\le (1+C' r q)t_0 .                         \tag{5}
$$
There are $j\le Cq$ steps. The product is at most $\exp(C r q^2)$ and $\sum\|h\|_\infty\le C q^2\|d\eta\|_2$. Gauge covariance of $B$ means the final base frame is a product of the successive site gauges evaluated at the corresponding nested sites. Its angular speed is at most this sum, by bi-invariance. Undoing it costs at most $C r q^2\|d\eta\|_2$ on the terminal face, since that face is within $C r$ of identity. This proves (3). Integrate along straight segments in the convex ball.

## 3. An integral on one open cube

Let $Z_r$ denote the unnormalized open Wilson integral on the invariant ball above and $X=d_P(U_j)$ for the chosen target. For $b\ge C m^2$ on that ball, (2) of [the cube calculation](WILSON_CUBE_COULOMB.md) and (3) give
$$
                     \mathbb E_r e^{\tau b X}\le C                    \tag{6}
$$
for a fixed $\tau>0$. Indeed the three imaginary components in the original slice frame have mean zero by simultaneous conjugation. Each satisfies $\Pr_r(|f|>s)\le2e^{-c b s^2}$. The face is near identity, so $X\le|\operatorname{Im}(U_j)_P|^2$. Integrate the union bound on the three components. Here the open-box sliced expectation evaluates the scalar observable exactly by gauge invariance.

For arbitrary links, $X\le C S$ on the open cube. For small total action use the deterministic nested estimate, and above the fixed threshold use $X\le2$. Decrease $\tau$ so $\tau X\le S/2$. Outside the invariant ball $S\ge c r^2$ by (1) of the cube calculation. Also $Z_r\ge e^{-C m^4\ell}$ by restricting every original link to angular radius $b^{-1/2}$, provided $m^4/b\le c' r^2$. The Haar cap volume is at least $c b^{-3/2}$ and the resulting action is at most $C m^4/b$. Thus if $m^4\ell\le c'' b r^2$, the entire open integral with insertion satisfies
$$
               \int e^{-bS+\tau b X}\,dU \le (C+1)Z_r .                \tag{7}
$$
In fact the unnormalized complement contributes at most $e^{-cb r^2/2}\le Z_r$. The stated condition $L^4\ell^5\le a b$ ensures all these requirements by choosing $a$ sufficiently small, since $m\asymp M L$ and $r=r_*/\log^2(2m)$. This also holds for a reflected target and reflected cube.

## 4. Tiling and reflection

Take a fixed large power of two $M$ and partition the torus by coordinate planes through lattice sites, spaced $s=M L$ steps apart. Use closed tiles between consecutive planes. Each contains a **disjoint** open cube with vertices at offsets $1,\ldots,s-1$ in every coordinate, of side $m=s-2$ steps. Center the supports of the insertions well inside these cubes. For a template insertion in an even tile, prescribe its reflection in each coordinate of odd tile index. Thus any reflection across a tile plane interchanges the prescribed functions in the two halves. Each function is supported only on links of its own open cube. Take $n\ge2s$.

Let $N=(n/s)^4$ and $Z(T)$ be the torus integral with $e^{\tau b X}$ inserted on tiles $T$ with these prescribed orientations. For $T$ all tiles, drop every price outside the open cubes. All remaining integrals factor and (7) gives $Z({\rm all})\le((C+1) Z_r)^N$. For the ordinary denominator,
$$
                      Z(\varnothing)\ge Z_r^N e^{-C N s^3\ell}.        \tag{8}
$$
Indeed restrict each open cube to its invariant ball. At fixed internal fields use each cube's rooted frame and extend the combined gauge to the remaining vertices. This is just a Haar translation of the remaining links conditional on the internal fields. Restrict those links to angular caps of radius $b^{-1/2}$ in the new frame. There are $O(Ns^3)$ of them. The omitted faces also number $O(Ns^3)$. A face price is bounded by a constant times the sum of its four squared link chords from identity. By (6) of the cube calculation each internal link has expected squared chord $O(1/b)$ in this frame, under the independent restricted laws. The remaining links satisfy that bound deterministically on their caps. Jensen's inequality for the exponential charges $O(Ns^3)$ in the negative logarithm for all omitted prices. Including the cap volumes proves (8).

For any $T$,
$$
 \log Z(T)-\log Z(\varnothing)
 \le\frac{|T|}{N}\left(\log Z({\rm all})-\log Z(\varnothing)\right).
                                                                          \tag{9}
$$
To see this, reflect across any tile plane and its opposite. At fixed tangential links on both planes, the original Wilson integrand factors into two mirrored half integrands with the seam prices shared equally. Reflected normal links reverse orientation, preserving Haar. Face traces are unchanged. Cauchy–Schwarz gives $Z(T)^2\le Z(T_+)Z(T_-)$ where each half pattern is copied by reflection into the other half. The two new cardinalities sum to $2|T|$. Subtract the affine interpolation on the right of (9) from the left and choose a maximizer. Both reflected patterns must again maximize. If a tile is occupied, duplicate it into two contiguous occupied tiles by reflecting through a side and retaining the half containing it. Double the occupied interval successively to the full periodic length, then repeat in the other axes, retaining the already filled rectangular block in the chosen half. This works because $n/s$ is a power of two. The all-occupied pattern has excess zero, as does the empty one. This proves (9).

Finally split $F$ by the six orientations and the coarse base coordinates modulo $2M$. For each class translate the tiling origin to put those bases at the designated central position of tiles with all indices even. There is at most one mark per such tile. Apply (9) with (7) and (8) to the class. Hölder over the $6(2M)^4$ classes reduces $\tau$ by this fixed factor and gives (1).

## 5. Propagation to the final level

Let $L_*$ be the largest power of two with $L_*^4\ell^5\le a b$, and take $L=2^j=\min(L_*,2^k)$. A defect forces a level-$j$ cube of side at most $C 2^{k-j}$ to have energy at least $\eta=\min(\epsilon_*,\delta/3)$ by [the nested estimate](WILSON_SYM27_ACTION.md#4-summing-the-nonlinear-error-without-a-loss-per-step). From the specified sites select at least $|\Gamma|/C$ with pairwise disjoint such cubes, by bounded overlap on the translated grid. For $u$ selected cubes apply (1) to the union of their faces. The log probability is at most
$$
                    u\big[C 16^{k-j} L^3\ell-c b\eta\big].
$$
For $L=2^k$ the first term in brackets is $o(b)$ uniformly. Otherwise $L\ge(a b/\ell^5)^{1/4}/2$ and the first term is at most $C 16^k \ell^{9/4}/b^{1/4}$. This proves (2).

The estimate is for a prescribed set of local defects under the original Wilson measure. The largest side here grows as a power of $b$. The number of doubling steps remains $O(\log b)$. No correlation decay at a fixed physical separation, change of the running coefficient, or lower bound on the gap of discarded transfer modes follows from this calculation.
