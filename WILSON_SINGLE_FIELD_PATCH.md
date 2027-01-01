# A single physical patch of one unpinned intermediate field

28 December 2026 · Conditional criterion for review · [Four-cut argument](WILSON_FOUR_CUT_COERCIVITY.md) · [Patch comparison](WILSON_TORUS_PATCH_TRANSPORT.md) · [Periodic coefficients](WILSON_TORUS_BOX_DISSIPATION.md) · [Finite probability version](WILSON_SLAB_PATCH_DISCRETIZATION.md)

## 1. Local test

Fix a physical spacing $L\in\mathbb N$, $L>0$, and any $0<\sigma<1$. Use the common-coefficient auxiliary four-cubes of [the weak variance implication](WILSON_FOUR_CUT_COERCIVITY.md) with all its trace, analytic and reconstruction inputs. Assume also the [two-way circuit](WILSON_REVERSIBLE_POSTERIOR_MAP.md) and [whole-torus estimate](WILSON_TORUS_RESAMPLING.md) under their stated sampled-history assumptions, including the uniform large-period estimates and the fixed calendar with $b_i=B+\xi\log D_i$.

Fix a row $n,\gamma$ of [the buffered threshold table](WILSON_TORUS_BOX_DISSIPATION.md#3-thresholds). Choose a sufficiently large admissible physical period $P$ divisible by $16L$, and the first intermediate level $h$ with
$$
                  D_h\ge P^{3+3\sigma}.
$$
One may use any fixed admissible level with $P^{3+3\sigma}\le D_h\le P^{3+4\sigma}$. The indicated choice fits this range eventually by the ratio control. At every sufficiently deep refinement $N>h$ use **only the links of the actual field $U_h$ on**
$$
            C=[-3L,(n+2)L]^4 .
$$
Locate links by their starting sites. Put $W=\{-1,\ldots,n\}^4$, $B_i=Q_{3L/4}(Li)$ and $A=\bigcup_{i\in W}B_i$. For the patch record $Z=U_h|_C$ define
$$
       V(S,f)=\mathbb E\operatorname{Var}(f\mid Z\text{ off }S).
$$
There are no further observations to hold fixed, no tags and no lower fields in the test. Use just this one patch at one location. The sufficient **open estimate** is
$$
 \boxed{\displaystyle
            \sum_{i\in W} V(B_i,f)
                  \ge\gamma V(A,f)-e^{-P^{3+2\sigma}}
                           \quad\text{for all real }|f(Z)|\le1.}    \tag{1}
$$
Use the same fixed $P$ throughout the family of sufficiently large reference volumes, and the corresponding actual reference bare coefficient at every sufficiently fine mesh. Thus while $Z$ has a fixed number of coordinates, its probability law can still depend on the reference and cutoff. In particular (1) at one finest mesh does not suffice.

Under the stated hypotheses, (1) implies a selected physical mass gap of at least $1/(60P)$. For instance one may try $n=32$ and $\gamma=1/10$, or $n=64$ and $\gamma=1/40$. The coefficient on the true patch is unknown. All sizes and constants in the sufficiently large and sufficiently fine qualifications can depend on the fixed inputs. No effective upper bound on the needed $P$ is asserted.

## 2. Proof of the reduction

Apply the [transport proof](WILSON_TORUS_PATCH_TRANSPORT.md) with empty $J$ and with the retained lower record stopped at $h$ itself. More explicitly, the true record for the update inequalities is just $U_N$, the input to the circuit is $U_h$ with independent uniforms, and all higher records except the simulated fine field are discarded after the comparison. The recovered uniforms are read using the original forward randomness from the fine field as in [the prediction comparison](WILSON_BOX_PREDICTION_SANDWICH.md#3-predicting-from-the-auxiliary-exterior). The independent extension, supports and the two predictor inequalities are unchanged. Exterior substitution now uses only the plaquette collar. In particular **translation invariance of the original Wilson law** gives the resulting fine inequality at every translate of the window, regardless of the equivariance of the circuit or the intermediate law.

For the fine residuals $D_i$ at radius $.77L$ and $K=\sum_iD_i$, [the periodic estimate (3)](WILSON_TORUS_BOX_DISSIPATION.md) now gives
$$
             \|K f\|^2\ge\lambda\langle f,K f\rangle
                                     -C P^4 e^{-P^{3+2\sigma}}      \tag{2}
$$
on all real $|f(U_N)|\le1$. Indeed $b_h=O(\log P)$, so the full TV error from the circuit is at most $e^{-2P^{3+2\sigma}}$. The constant $\lambda>0$ is fixed.

For $f_t=e^{-tK}f$ and $E_t=\langle f_t,K f_t\rangle$ use the boundedness-preserving Poisson series. Differentiating (2) in the form $E'_t=-2\|K f_t\|^2$ and integrating gives
$$
        E_t\le e^{-2\lambda t}E_0+C'P^4e^{-P^{3+2\sigma}} .
$$
At $T=P^{3+2\sigma}$ this is below $e^{-P^{3+\sigma}}$, since $E_0\le(P/L)^4$. Use [the torus bound (1)](WILSON_TORUS_RESAMPLING.md) on $f_T$ with $a=L/8$, $t=P^3$ and $\epsilon<\sigma/3$. Each small cube is contained in its nearest fine update cube. Only a fixed number use each center. Thus $\operatorname{Var}(f_T)\le2e^{-P^3}$ eventually. Finally
$$
 \operatorname{Var}(f)
     =\operatorname{Var}(f_T)+2\int_0^T E_t\,dt
             \le \lambda^{-1}E_0+ e^{-P}.
$$
This is precisely the [unpinned sufficient estimate (1)](WILSON_FOUR_CUT_COERCIVITY.md). That proof uses a second comparison at a smaller physical radius, and converts the result to the stated mass conclusion.

## 3. One finite array of cell probabilities

Use the finite-partition argument of [the rounding lemma (1)–(3)](WILSON_SLAB_PATCH_DISCRETIZATION.md), now without any lower-kernel assumption. For $N>h$ the density on this patch has log oscillation at most $C b_{h+1}\sum_e\operatorname{dist}(x_e,x'_e)$ between two entries. This follows from the last noise score bound by conditioning on the input and tags and then mixing, as in §3 there. Therefore if each of the $p$ link coordinates is partitioned into cells of diameter at most $\tau$ the TV error $b$ in that lemma is at most
$$
                       e^{C b_{h+1}p\tau}-1 .
$$
Writing $E=\exp(-P^{3+2\sigma})$, it would suffice to bound the signed quadratic maximum over a finite reading grid by $E/2$ with cell probability error $b'$ in TV and covering radius $d$ in value, where
$$
                   (|W|+\gamma)(4b+4b'+2d)\le E/2 .
$$
A common partition works for all the meshes under these assumptions. This finite formulation can be extremely large. No numerical determination of its sign or bound on its Wilson probabilities is supplied here.
