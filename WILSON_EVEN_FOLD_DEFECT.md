# The odd-reflection cost of using an even convolution

28 December 2026 · Conditional reduction · [Odd convolution](WILSON_ODD_FOLD_TUBES.md) · [Inversion squares](WILSON_SCREW_SQUARES.md) · [A sufficient ground-state test](WILSON_ODD_REFLECTION_COST.md)

## 1. A test confined to one reflection parity

Use the ordinary Wilson extraction of the first link at a physical width $r$, including its real compact estimates at all positive ratios, common coefficient, compatible meshes, pressure comparisons and integer labels. Lengths are in units of $r$, energies multiplied by $r$. On spatial axes $u,v,y$ of lengths $1,1,s$, let $G_0,G_E,G_I$ be the neutral zero-momentum gaps with all parities, even site parities, and even site parities plus $u,v$ exchange invariance, respectively, as in that link. All gaps are lower limits after removing the Perron vector once. Write $G_-(s)$ for the gap in the space
$$
     \text{electric neutral},\qquad p_y=0,\quad R_y=-1 ,
                  \qquad p_u,p_v\text{ unrestricted},
$$
where $R_y$ is site reflection. In particular moving states even under $R_y$ are unrestricted.

Put $P=1+Y(1/8;1,1,1)\le c_*Q^4/(1+\log Q)^5$ with $Y$ the ordinary log thermal trace in Perron units, $Q$ large and $c_*$ sufficiently small. Fix $d\ge0$ and take
$$
 \delta=Q^{-d},\quad B=2^{\lceil(d+5)\log_2 Q\rceil},\quad
 t=\lceil QB/\delta\rceil,\qquad
 s_*=B/8,\quad s_-=B/4,\quad s_0=B/2,\quad s_+=3B/4.
$$
These sufficient tests involve only rectangular spatial periods:
$$
 \begin{split}
 G_0(s_+)&\ge100\delta,\qquad G_E(4t)\ge Q,\\
 G_I&\ge Q\quad\text{on the invariant grid through }11B,\\
 G_-(s_-),G_-(s_+)&\ge\delta .                                    \tag{1}
 \end{split}
$$
No odd test at the midpoint is needed. The last line can also be replaced by $G_-(s_+)\ge 6\delta$ by the marked comparison given below. This reduction will give a physical neutral gap on all sufficiently large even cubes of sufficiently fine meshes on the extraction. The hypotheses, including the energy estimates, are open for a refining physical family.

## 2. The signed error is a positive partition with a factor two

Use $D(s,t)=t h(s)+Y(t;1,1,s)$ after bulk and planar subtraction, as in [the square estimate](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle). We have $0\le s h(s)\le P/4$ with $s h(s)$ nonincreasing on $s\ge1/8$. Since $P/(B\delta)\to0$, for $s=s_*,s_-,s_0,s_+$,
$$
  h(s)=o(\delta),\qquad
  D(s,T)\le T h(s)+2P+(P/2)\log s=o(QB)
                         \quad (t/2\le T\le2t).                   \tag{2}
$$
Here $T\ge s$ for large $Q$. By ordered comparison with left reference $s_*$, $G_0\ge 19\delta$ at the three points from $s_-$ to $s_+$. The comparison loses at most $h(s_*)$ at ratio at least $1/5$. To transport $G_-$ use the commuting projection onto longitudinal translations modulo a fixed integer, neutrality and $R_y=-1$, with no transverse projection. At $s_+$ one sufficiently large modulus detects every nonzero bounded-energy longitudinal index under the threshold by the integer lift. Use [the same determinant comparison](WILSON_INVARIANT_TUBES.md#2-lattice-projections-and-the-complex-variable), taking a difference for the two reflection signs in the group sum. The two individual projected traces have a common holomorphic domain at fixed modulus by the free-translation and reflected readings. Factor the ordered spectrum by the [ordinary determinant](WILSON_INVARIANT_TUBES.md#3-a-bound-independent-of-the-denominator). The other endpoint projection contains the desired subspace. This gives the claimed transport for the variant of (1).

Use the neutral trace $K(T,s;\alpha)$ closed by $R_y$ and a transverse translation $\alpha\in\mathbb T^2$, with the same two subtractions. Put
$$
  U_s=\int K(t,s;\alpha)^2\,d\alpha,\qquad V_s=K(2t,s;0),\qquad
  O_s=\sum_{i:\ {\rm neutral},\ p_y=0,\ R_y=-1}e^{2t(h(s)-E_i)}.
$$
On every common limit, even without the last line of (1),
$$
                    U_s=V_s+2O_s+e_s,\qquad
              |e_s|\le e^{-QB/4}\qquad (s=s_-,s_0,s_+).           \tag{3}
$$
Indeed [the signed Fourier formula](WILSON_ODD_FOLD_TUBES.md#2-what-the-odd-power-preserves) leaves at most one level per transverse label below energy $\delta$ by $G_0\ge19\delta$. The sum of the absolute omitted coefficients, counting the underlying terms before any cancellation, is at most $\exp\{t h(s)/2+D(s,t/2)-t\delta/2\}$ at $t$ and the analogous bound at $2t$. On the retained list Parseval squares each signed coefficient. At $2t$ adding twice the negative-parity contribution does exactly the same. Restoring the tails costs at most $e^{-QB/4}$ by (2), since each retained coefficient at $t$ has size at most $e^{o(QB)}$. Continuity and Parseval on the torus follow from the earlier-clock absolute bound and the integer lifts, as in the linked proof.

## 3. An integrated square recovers the pressure

Put $H=h(4t)/2$, $v=BH/4$, and $\mathcal D_v X=e^v X_-+e^{-v}X_+-2X_0$, with subscripts denoting lengths. The folded reading at zero displacement has two identical end functionals on the ordinary spatial rectangle with long length $4t$. They are neutral, translation invariant and even under all three site reflections by [the endpoint calculation](WILSON_TWO_LENGTH_FOLD.md#2-two-readings-with-different-restrictions). The earlier folded sum at $s_*$ is bounded by $e^{D(s_*,2t)}$. Consequently
$$
    V_s=C e^{sH}+R_s,\quad C\ge0,\qquad
    0\le R_s\le \exp\{D(s_*,2t)-(s-s_*)Q/4\}
                \le e^{-QB/40}.
$$
Here $C$ does not depend on $s$ and $h(4t)=o(Q)$. The operator $\mathcal D_v$ annihilates the leading term. Under (1) the odd sums $O_-,O_+$ are at most $e^{-QB/2}$ by (2) and the earlier clock at $t$. The midpoint odd sum enters with a **minus** sign. Thus by (3) and $v=o(QB)$,
$$
                        \mathcal D_v U\le e^{-QB/50}.              \tag{4}
$$
In fact it suffices that $\mathcal D_v O\le e^{-QB/40}$. This alternative involves the odd partition alone and permits individual low states.

At each $\alpha$, the three numbers $a,b,c$ given by $K(t,s;\alpha)$ in increasing order of the length are nonnegative and $b^2\le ac$ by [the shifted fold](WILSON_FOLDED_MOMENTA.md#2-a-positive-integral-bounding-every-fourier-coefficient). Thus
$$
   \left(e^{v/2}\bar a-e^{-v/2}\bar c\right)^2
     \le \int(e^{v/2}a-e^{-v/2}c)^2
     \le \mathcal D_v U .
$$
The averages are the zero transverse coefficients and differ from $e^{t h(s)}$ by at most $e^{-QB/3}$ by the cutoff argument in §2. Since $v\ge0$ and $h(s_-)\ge3 h(s_+)$,
$$
 2t h(s_+)\le e^{v/2+t h(s_-)}-e^{-v/2+t h(s_+)}
                  \le e^{-QB/120}.                               \tag{5}
$$
This bounds $B h(B)$ by the same upper bound. No lower estimate at any translated closing has been used.

Apply [the invariant-grid return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect) with small enough fixed $\beta$ on the grid for (5). It gives $p_3(1,1,1/2)\le e^{-cQ}$. Returning $G_0(s_+)$ to 1 with left reference $1/2$ now gives $G_0(1)\ge\delta/B$ for large $Q$. This is inverse polynomial, so the [dyadic argument](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) gives the asserted conclusion. As in that argument, a selected continuum field gap requires its separate local compatibility and reconstruction inputs.

## 4. What a failure would require

If the other tests hold but the return (5) fails, a low negative-parity state must occur at one of the two endpoints. Even-parity modes alone, regardless of how many distinct momenta they occupy, cannot obstruct this argument. The [matrix reading](WILSON_REFLECTION_MATRICES.md) gives two different positivity constraints on such a state.

