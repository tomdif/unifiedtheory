# Comparing adjacent grids in a reflected norm

27 December 2026 (New York) · Proof for review · [Binomial spectral test](WILSON_SPECTRAL_BINOMIAL.md) · [Companion M20–M26](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/products.md) · [Aligned sampling and reflection](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/decay.md#4-removing-the-large-bounds-of-the-primary-approximations)

## 1. Setup

Use the original four-cube family with fine level $N$, physical period $P$ and grid divisors $D_i$ of the companion comparison. Assume the hypotheses and estimates of its product and sampling arguments, **including the one-factor replacement argument of §4 of the product proof**, and the usual original Wilson transfer with positive spectral powers. We do not assume its infrared hypothesis M27. Fix positive time margins, positive within-word time separations, bounded positions and fixed labels at bounded weights for a word of $k$ points. Use placements on intermediate grid $h$, embedded in the finer grids, $h$ sufficiently large with these data fixed. Put $b_i=B+\xi\log D_i$.

For each $i=h,\ldots,N$ define
$$
               V_i(U_N)=\mathbb E\left[\prod_{a=1}^k
                  g_{i,a}(U_i)\,\middle|\, U_N\right].
$$
Thus $V_N$ is the actual word on the original fine field. The placements are held fixed throughout the comparison. For $i<N$ we use the **joint** forward sampling from the actual fine field. The reflected choices are the reflected conjugates, including on the intermediate levels. For any original field readings $F,G$ in a common fixed slab write
$$
       C_r(F,G)=\mathbb E[(\Theta F)\tau_r G],\qquad C_r(F)=C_r(F,F)
$$
at integer physical delays $r\ge0$ for which there is a free closing gap. Use a common upper bound on the slab width and leave fixed margins. The forms are positive semidefinite by [the original Wilson transfer](WILSON_THERMAL_HOLE.md), including for cross terms between observations obtained by different sampling procedures.

The following estimates hold with constants uniform in $h,N,P$ and the indicated placements at all sufficiently large $h$:
$$
 \begin{split}
  C_r(V_N-V_h)&\le e^{-b_h^{19}/2},                               \tag{1}\\
  \|V_h\|_\infty&\le e^{k b_h^{27}},\qquad
  C_0(|V_h|)\le e^{C_k b_h^6}.                                    \tag{2}
 \end{split}
$$
In (1) we allow every integer $r$ with both groups still separated on the periodic cube, for example every fixed $r$ once $P$ is large. In particular the constant does not grow with $r$. The estimate is on a **difference of vectors** in a reflected form. Estimating only the difference of their two squared lengths would not prove it.

## 2. The mixed terms

Consider $C_r(V_i,V_{i+1})$ and the other three pairings at these two levels. They equal the corresponding joint sampled expectations with one word reflected and one delayed. In fact the forward read cones of the two groups are disjoint by the fixed margins and separation, as in the aligned sampling proof linked above. The radii shrink uniformly in levels at least $h$. Given $U_N$ the two draws in those cones use independent auxiliary randomness. The integer displacement and the reflection are symmetries of all the embedded grids.

Change one factor of a sampled product from level $i+1$ to $i$, while **every other factor may be at either of those levels**. All $2k$ placements on the two sides are separated. The bound in the proof of (M26), with $2k$ factors, gives an absolute error at most $3e^{-b_i^{19}}$ per replacement for large $i$. To specify the use of that proof, first replace the other finer factors by their local conditional expectations using (V14), with the distinguished finer variable allowed its full conditional. The other factors now depend only on grid $i$. The two full conditional means for the distinguished insertion cancel against them by (M11) and the tower rule. Replace the two remaining approximation errors by the long-minus-short terms of (M21) and undo the conditional comparison after taking absolute values on the other factors. Each resulting term is bounded by (M24), which allows any assignments to these two adjacent grids. The comparison and truncation errors are absorbed as in (M26). This is also the argument for the final change at $i+1=N$. There is no need to apply a conditional density error to the original unbounded insertion.

Consequently
$$
  C_r(V_{i+1}-V_i)\le6k e^{-b_i^{19}}.
$$
Indeed split the expansion into differences with the first argument fixed, once at each of the two levels, changing $k$ factors of the second argument in each. The conjugate left argument presents no problem by the reflected approximation rule. The triangle inequality for the seminorm $\sqrt{C_r}$ gives
$$
   \sqrt{C_r(V_N-V_h)}
           \le\sqrt{6k}\sum_{i=h}^{N-1}e^{-b_i^{19}/2}.
$$
Since $b_{i+1}-b_i\ge\xi\log3$, the squared sum is at most the right side of (1) for sufficiently large $h$.

The sup bound in (2) is immediate. By conditional Jensen and the disjoint cones, $C_0(|V_h|)$ is bounded by the joint absolute product on the single grid $h$. Apply (M22) to all $2k$ of those factors, retaining the remote nonnegative test each time. Each remaining event uses only its own separated neighborhood. Hölder with exponent $2k$ on the final event indicators gives the bound $e^{2k b_h^6}$ for the main terms by the weighted coefficient bound in (M22). The at most $2k$ additive errors are bounded by $2k\exp(-b_h^{200}+2k(b_h^{75}+b_h^{27}))$ using the unweighted coefficient and sup bounds. This proves (2).

## 3. A stable polynomial comparison on growing periodic cubes

For fixed $n$ even and fixed integer $\ell>0$ define $J_n(F,G)$ by [the binomial formula](WILSON_SPECTRAL_BINOMIAL.md#1-a-binomial-test-with-a-fixed-normalization) using these finite pairings. It is a positive semidefinite form once the period allows every indicated delay. Indeed, by the original periodic transfer the multiplier for an energy difference $\Delta$ is
$$
        w_n(x)=[4x(1-x)]^n,\qquad x=e^{-\ell\Delta}\ge0 .
$$
The matrix weights for the readings at zero delay are positive semidefinite and the multiplier is nonnegative also for $x>1$. Use free ticks on both sides of the slab and in the closing gap, so zero eigenvalues of the transfer drop out.

One cannot use $w_n\le1$ on the whole periodic list. However for $x\ge0$ and every integer $R>2n$,
$$
          w_n(x)\le1+4^n(9/8)^{2n-R} x^R .                        \tag{3}
$$
Up through $9/8$ the absolute value of $4x(1-x)$ is at most one. Above it use $4^n x^{2n}$. Multiplying (3) by the positive weights and using (1) at $0$ and $R\ell$, then taking the ordered upper limits and **then** $R\to\infty$, gives
$$
    \boxed{\displaystyle
       \limsup_{P\to\infty}\limsup_{N\to\infty}
                        J_n(V_N-V_h)\le e^{-b_h^{19}/2}.}           \tag{4}
$$
In particular there is no cost $8^n$. The displayed bound is the same for every finite even $n$ and every admissible $h$. The auxiliary delay $R\ell$ is held fixed through the orders of limits. The same proof works for any polynomial nonnegative on the nonnegative axis and bounded by one on $[0,1]$, replacing the constant one in (3) by $1+\epsilon$, changing $9/8$ to $1+c_\epsilon$ and using the degree and absolute coefficient sum on the far tail, then sending $\epsilon$ to zero.

This use of positivity permits $n$ much larger than the degree accessible by individual replacements in the alternating sum. It is used in [the event test](WILSON_ONE_PROBABILITY_AVERAGE.md). Nothing in the comparison proves a gain on $J_n(V_h)$.

