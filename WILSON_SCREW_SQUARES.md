# Squaring the inverted trace before averaging the shift

28 December 2026 · Conditional proof for review · [Inversion identity](WILSON_SCREW_INVERSION.md) · [A spectral sufficient condition](WILSON_SCREW_SPECTRAL_TEST.md) · [Odd convolution method](WILSON_ODD_FOLD_TUBES.md)

## 1. A scalar test with no spread assumption

Use the same $SU(2)$ Wilson extraction, subtractions, units, $P,Q$ and gap notation as in [the odd convolution criterion](WILSON_ODD_FOLD_TUBES.md#1-one-translation-distribution-and-zero-momentum-gaps). Here
$$
 B=2^{\lceil3\log_2 Q\rceil},\quad
 s_-=B/4,\qquad s_0=B/2,\qquad s_+=3B/4,\qquad s_*=B/8 .
$$
Use $t=B$ and the [neutral trace with full inversion](WILSON_SCREW_INVERSION.md) at spatial sizes $(1,1,s)$ and seam displacement $2a$. The transverse shifts $a$ run through the entire uniform translation grid before refinement. Let
$$
 \begin{split}
     U_s&=\mathbb E_a L(B,s;a)^2,\qquad
     V_s=\mathbb E_a L(2B,s;a),\qquad W_s=U_s-V_s,\\
     v&=B h(4B)/8,\qquad
     \mathcal D_v W=e^vW_{s_-}+e^{-v}W_{s_+}-2 W_{s_0}.
 \end{split}                                                       \tag{1}
$$
Use the same volume subtraction for all the $L$ values, so in particular the two terms in $W_s$ have the same normalization. Limits can always be taken on common subsequences for these finitely many scalars. Assume
$$
 \begin{split}
  &G_0(s_+)\ge Q,\quad G_E(4B)\ge Q,\quad
      G_I\ge Q\ \text{on the invariant grid through }11B,\\
  &\limsup_{\rm mesh}\mathcal D_v W\le e^{-QB/64}.
 \end{split}                                                       \tag{2}
$$
The grid is chosen with $0<\beta\le1/4000$. The last condition is one sided. A sufficient form involves only the energies in self-inverse translation characters on shifted spatial tubes, as shown in [the spectral test](WILSON_SCREW_SPECTRAL_TEST.md). 

**Conclusion.** For $Q$ sufficiently large and the constant $c_*$ in the pressure bound sufficiently small,
$$
             B h(s)\le e^{-QB/500}\quad(s\ge B),\qquad
             p_3(1,1,1/2)\le e^{-cQ},\qquad G_0(1)\ge Q/(3B).
                                                                    \tag{3}
$$
This gives the uniform physical neutral gap on sufficiently large spatial cubes of sufficiently fine meshes in this extraction, just as in [the odd convolution conclusion](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect). The only extra test here beyond the ordinary energy inputs is (2)'s second line. No lower bound on the amount of transverse spread appears. The second line, the energy inputs and the required continuum estimates have not been proved for a refining physical family.

## 2. A sum of squares with nonnegative summands

Consider any common limit. At each fixed geometry the folded reading gives
$$
  L(B,s;a)=\sum_p b_p(s)\,e^{2\pi i p\cdot a},\qquad
  b_p(s)=\sum_i c_{pi}e^{s(h(2B)-E_{pi})/2},\qquad c_{pi}\ge0.     \tag{4}
$$
Here and below $a$ in the limiting notation is the fractional shift, and $E_{pi}$ are scaled ordinary excitation energies on $(1,1,2B)$. The index $p$ is transverse momentum. For precision, at finite mesh group the terms by the transverse character and by bounded energy. At $s_*$ the sum of all coefficients is at most $\exp D(s_*,B)$, since at $a=0$ the time reading drops to an ordinary rectangular trace on taking the absolute bound. For $s\ge s_-$ the sums above an energy cutoff $E>h(2B)$ are at most
$$
                 \exp\{D(s_*,B)-(s-s_*)(E-h(2B))/2\}             \tag{5}
$$
in upper limit, using the convergence of the ordinary leading exponent. The bounded-energy lists are finite with actual integer momentum lifts by the ordinary compactness and shift comparison on the doubled **rectangles**. The endpoint weights on each list can be extracted using the earlier sum at $s_*$. This proves (4) by a diagonal limit, with uniform convergence on the grids after identifying the integer lifts. In particular the mesh second moments converge to $\sum_p b_p(s)^2$ by Parseval. One could equally use the finite-group identity before passing to the limit.

Write $H=h(4B)/2$. At the second clock the average $V_s$ has the **zero** transverse coefficient of (4) with $2B$ in place of $B$. The endpoint symmetries proved in [the inversion identity](WILSON_SCREW_INVERSION.md#4-fourier-restrictions) and $G_E(4B)$ show
$$
              V_s=C e^{sH}+R_s,\qquad
        C\ge0,\qquad 0\le R_s\le e^{-QB/40}
                                    \qquad(s=s_-,s_0,s_+).
$$
Indeed use (5) at that clock with threshold $Q$, and $h(4B)=o(Q)$. All bounds $D$ with both arguments fixed positive multiples of $B$ are $O(P(1+\log B))=o(QB)$, by [the square estimate](WILSON_SQUARE_GAP.md#2-the-logarithmic-cost-on-a-long-rectangle). Since $v=(s_0-s_-)H=o(QB)$, $\mathcal D_v$ kills the vacuum term and $|\mathcal D_v V|\le e^{-QB/48}$.

At clock $B$, Cauchy–Schwarz gives $b_p(s_0)^2\le b_p(s_-)b_p(s_+)$. Therefore (2) implies
$$
 \begin{split}
 \sum_p\left(e^{v/2}b_p(s_-)-e^{-v/2}b_p(s_+)\right)^2
     &\le \mathcal D_v U\\
     &=\mathcal D_v W+\mathcal D_v V\le e^{-QB/80}.
 \end{split}                                                       \tag{6}
$$
In particular the reverse inequality $\mathcal D_v W\ge-e^{-QB/48}$ already follows from the ordinary folded test. The needed upper bound is the substantive extra input.

## 3. From the squares to the value at zero

No estimate on the magnitude of a momentum label as $Q$ varies is necessary. At ordinary clock $\tau=B/10000$ on $(1,1,2B)$ the number of states of energy through $Q$ is at most
$$
                  e^{\tau Q+D(2B,\tau)}\le e^{QB/5000}
$$
for large $Q$. Let $\mathcal P$ contain exactly the transverse labels occurring in that list. By (5), omitted labels contribute at most $e^{-QB/32}$ to either of the two sums of coefficients. Apply Cauchy–Schwarz on $\mathcal P$ in (6) and use $v=o(QB)$. This yields
$$
 \left|e^{v/2}L(B,s_-;0)-e^{-v/2}L(B,s_+;0)\right|
                                            \le e^{-QB/200}.       \tag{7}
$$
The key fact is the two positive readings of the Fourier coefficients at the first clock and of the zero coefficient at the second. A bound on a general $L^2$ norm alone would not control evaluation at a point.

In the **unshifted time** readings at $s_\pm$ the full inversion kills all non-self-inverse momenta. Bounded energies with order-two nontrivial momenta are excluded on these ordinary rectangles by the integer lift. The ordered comparison from $s_+$ with left endpoint $s_*$ gives $G_0(s_\pm)\ge Q/6$ as in [the odd power argument](WILSON_ODD_FOLD_TUBES.md#2-what-the-odd-power-preserves). Thus
$$
       |L(B,s_\pm;0)-e^{B h(s_\pm)}|\le
         \exp\{Bh(s_\pm)/2+D(s_\pm,B/2)-BQ/12\}\le e^{-QB/16}.
$$
Since $v\ge0$ and $s h(s)$ is nonincreasing, (7) gives
$$
 2 B h(s_+)\le B[h(s_-)-h(s_+)]\le
 e^{v/2+B h(s_-)}-e^{-v/2+B h(s_+)}\le e^{-QB/400}.
$$
This proves the long bound in (3). The remaining steps use [the same pressure continuation and return](WILSON_ODD_FOLD_TUBES.md#4-returning-to-finite-aspect), with the specified smaller $\beta$. In particular the root potential contradiction and the short vacuum estimate use only the ordinary invariant grid after the long bound.

