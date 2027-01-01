# Replacing the three cuts at fixed spatial resolution

30 December 2026 (New York) · Conditional argument for review · [Seed entropy](WILSON_SEED_ENTROPY.md) · [Direct decay](WILSON_DIRECT_SLICE_DECAY.md) · [Finite boxes](WILSON_SPATIAL_ENTROPY_BOXES.md) · [Progress](WILSON_MASS_GAP_PROGRESS.md)

## 1. The comparison

Work along a common family of ordinary periodic $SU(2)$ Wilson cubes of physical side $P$, with the original coefficient at each fine cutoff. Write $D_i$ for ticks per physical unit at level $i$ of the actual sampled history, $N$ for the finest level and $h<N$ for a retained level. Here $h$ is a **level**, not a time interval. Use $D_0=1$, $D_i/D_{i-1}\ge3$, $b_i=B_{\rm base}+\xi\log D_i$ with $\xi>0$, and the fixed base, scheduling, size, tag, posterior and coordinate hypotheses of [the seed estimate](WILSON_SEED_ENTROPY.md#1-the-single-site-estimate). In particular those hypotheses must hold uniformly in the volumes in use. Take $P D_N$ divisible by four and $P$ large. Choose integer $a$ sufficiently large for the one-reference bound on the log transfer trace also at physical times near $a/4$.

For $X=L,A,B$ center the record $X_i$ at physical time $0,a,2a$, respectively. At level $N$ take the full spatial cut. At each $h\le i<N$ use all spatial and internal temporal links in the closed strip of physical half-width
$$
                \eta_i=C_0 b_i^{82}/D_i .                         \tag{1}
$$
Round outward by at most one tick. In particular the number of retained time layers at fixed $h$ is independent of both $P$ and $N$. Put $T_i=(L_i,A_i,B_i)$. Use the [defect $\mathcal D=\mathcal D_{\lambda,K}$](WILSON_THREE_SLICE_ENTROPY.md#1-a-static-inequality-with-a-spatial-error-allowance) for fixed $0<\lambda<1$ and $K\ge1-\lambda$.

For $C_0$ sufficiently large and then $h$ sufficiently large,
$$
 \boxed{\displaystyle
 \limsup_{N\to\infty}\frac{|\mathcal D(T_N)-\mathcal D(T_h)|}{P^3}
 \le C_{a,\lambda,K}\big(\eta_h+\exp(-c b_h^2)\big).}              \tag{2}
$$
The constants on the right work for all sufficiently large admissible $P$. In particular one may take $N\to\infty$, then $P\to\infty$, and only then $h\to\infty$. The strips on the right use the true marginal of the forward sampling, with the same complete draw for all three observations. The proof does not treat the induced action as a nearest-neighbor action.

## 2. A product of three posterior kernels

Let $\ell_i=\lceil b_i^{82}\rceil$. The adjacent-level assumptions give $b_i-b_{i-1}=O(\log(2+\log b_i))$. Thus $b_{i-1}^{82}/b_i^{82}\to1$. Since $D_i/D_{i-1}\ge3$, the margin $\eta_{i-1}-\eta_i$ covers $(\ell_i+\mathcal L_{b_i}+4)/D_{i-1}$ for all $i>h$, by first choosing $C_0$ large. This is also true for the final step with a zero-width target. Reconstruction uses only a polylogarithmic extra radius $\mathcal L_{b_i}$, including rounding and link endpoints. The three seed lists have disjoint $\ell_i$ neighborhoods with room to spare as $\eta_h\to0$. Each list has at most $C P^3 D_{i-1}^3 b_i^C$ sites by projection.

Let $K_i^X$ be the conditional kernel of $X_i$ given $X_{i-1}$. By [the one-step product estimate (5)](WILSON_SEED_ENTROPY.md#4-several-regions-in-the-same-step),
$$
 \begin{aligned}
 e_i&=\mathbb E\, D_{\rm KL}\left(
    \mathcal L(T_i\mid U_{i-1})\ \Big\|\ \prod_X K_i^X(X_{i-1},\cdot)
                                          \right)\\
 &\le C P^3 D_{i-1}^3 b_i^C e^{-c b_i^2}
                         \le C P^3 e^{-c' b_i^2},\\
 E_h&=\sum_{i=h+1}^N e_i\le C P^3 e^{-c'' b_h^2}.                 \tag{3}
 \end{aligned}
$$
Here $\log D_{i-1}\le b_i/\xi$ and $b_i-b_h\ge(i-h)\xi\log3$. The exponent 82 is simply a choice giving two powers of $b_i$ beyond the length exponent in the assumed estimate.

Keep **all** of $U_h$. Start an alternative law with its true marginal, and generate only the three record paths from $h$ to $N$, separately using $K_i^X$. The divergence of the true joint law of $U_h$ and the paths to this alternative is at most $E_h$. Indeed in the chain rule at level $i$ the true conditional on the preceding records and $U_h$ is a mixture of $\mathcal L(T_i\mid U_{i-1})$. This follows from the Markov property of the full forward history in level order, including in reverse order. The alternative kernel is measurable in the preceding records. Conditional convexity bounds that step by $e_i$ after averaging. There is no assertion that the projected paths themselves are Markov.

Projecting to the endpoints gives kernels $K^X$ obtained by composition, with
$$
 \mathbb E\,D_{\rm KL}\left(\mathcal L(T_N\mid U_h)
                    \ \Big\|\ \prod_X K^X(X_h,\cdot)\right)\le E_h. \tag{4}
$$
This comparison retains even those coarse links outside all the strips.

## 3. How much information either replacement can lose

Fix one of the three letters $X$. Write $Y_i$ for the other two records. Put
$$
 J_i^X=I(X_i;Y_i),\qquad M^X=I(X_N,X_h;Y_N,Y_h).
$$
Marginalize (4) to $(T_h,T_N)$ and split the divergence between the $X$ and $Y$ outputs. Explicitly the difference
$$
 \begin{aligned}
 M^X-J_h^X
  &= I(X_N;Y_h\mid X_h)+I(Y_N;X_h\mid Y_h)
                               +I(X_N;Y_N\mid X_h,Y_h)\\
  &\le E_h
 \end{aligned}                                                      \tag{5}
$$
is obtained by replacing the two comparison kernels by the true group conditionals given their own coarse input, which minimizes the divergence. It follows in particular that $I(X_N;Y_N,Y_h\mid X_h)\le E_h$. By projecting (4) onto the $X$ output alone we also have
$$
                   I(X_N;U_h\mid X_h)\le E_h .                     \tag{6}
$$
This is useful when further distant observations are added to the conditioning.

In the forward direction, the patch and tag cones for generating $X_h$ extend at most $C\sum_{i>h}\mathcal L_{b_i}/D_{i-1}$ beyond its strip. This is $O(\mathcal L_{b_h}/D_h)$ since $D_{i-1}/D_h\ge3^{i-1-h}$ and $b_i\le C(b_h+\log(D_{i-1}/D_h))$. The [forward construction](WILSON_GUARD_RECOVERY.md#2-an-exact-separator-before-marginalization) can therefore generate $(X_N,X_h)$ from a fine slab $F_X$ of half-width $r=\lceil C\eta_h D_N\rceil$ around $X_N$. The three maps use independent private randomness given the fine slabs, since their full cones are disjoint. Increase $h$ so $r\ll aD_N$.

By data processing $M^X$ is at most the information between $F_X$ and the other two fine slabs. Starting with the fine cuts, enlarge one cut at a time. Each increase is bounded by the information between the added slab and the opposite records given the center cut. If there is another record on the same side, move it into the opposite list for this upper bound, by the chain rule. All other records are outside distance $g=\lfloor aD_N/2\rfloor$ from the center. Therefore the [thin-slab inequality (5)](WILSON_THREE_SLICE_LOOPS.md#4-going-from-a-middle-cut-to-its-thin-slab), with $u=\lfloor g/2\rfloor$, gives
$$
   0\le M^X-J_N^X\le
       \frac{6r}{g-u}\,[Y(u)-Y(PD_N)] .                            \tag{7}
$$
Here $Y(t)=\log\operatorname{Tr}Q^t$ is the fine Perron-normalized log trace. The right side divided by $P^3$ has mesh upper limit at most $C_a\eta_h$. In particular $I(X_h;Y_N,Y_h\mid X_N)$ is bounded by (7).

Finally apply [the replacement lemma (2)](WILSON_THREE_SLICE_LOOPS.md#2-replacing-a-triple-without-restricting-its-messages) in both directions. Every conditional information there is bounded by one of (5), (7) by discarding observations on the other side. The sum of its coefficients is $2+\lambda+3K$. This proves (2). The use of the mixed records in (7) controls all depths at once.

## 4. What the estimate buys

It suffices to produce errors tending to zero on a sequence of fixed resolutions. A single fixed $h$ leaves the explicit allowance in (2). At fixed $h$ one can further reduce the calculation to [one bounded spatial region with observed boundary data](WILSON_SPATIAL_ENTROPY_BOXES.md). The unknown estimate concerns the joint law **at** the retained level. Neither (4) nor (7) bounds the correlations propagated by that law.
