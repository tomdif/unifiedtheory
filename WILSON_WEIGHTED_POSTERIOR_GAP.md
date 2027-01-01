# A weighted posterior variance inequality at the fluctuation scale

27 December 2026 · Proof for review · [Stack model](WILSON_AVERAGED_STACK.md) · [Energy moments](WILSON_STACK_ENERGY_MOMENTS.md) · [Exchange](WILSON_FIXED_RANGE_EXCHANGE.md) · [Interpolating densities](WILSON_RAW_BRIDGE_COSTS.md)

## 1. Result for the directly sampled Wilson stack

Take the bare $SU(2)$ Wilson probability and $J$ successive normalized scale-two isotropic observations as in [the model statement](WILSON_AVERAGED_STACK.md#1-statement), $N=2^J$. Denote the lower fields in the simultaneous tree section by $U$, the output by $V$. Fix any deterministic subset $F$ of the free links and record $D=(V,U_F)$. Write $\nu_D$ for the conditional law of the remaining links. The four periods can be arbitrary multiples of $N$. All the averages over $D$ use the actual data marginal.

There is a polynomial $P=C N^k$, independent of the periods, such that for $b\ge P$ there are nonnegative weights $W_e(D,U)$ independent of the test function satisfying
$$
 \boxed{\begin{aligned}
 \operatorname{Var}_{\nu_D} f
       &\le\sum_{e\notin F}\mathbb E_{\nu_D}
                              [W_e(D,U)|\nabla_e f|^2],\\
        \sup_{e\notin F}\|W_e\|_{L^{1+1/P}(D,U)}&\le P/b .
 \end{aligned}}                                                       \tag{1}
$$
The first inequality is for almost every $D$ and all real smooth readings of the remaining links. Parameters in the reading can depend on the data. The norm on the second line includes **both** the inside sample and the data. This is important. One cannot replace $W_e$ by $P/b$ inside the first line.

For one step this gives a fixed exponent strictly greater than one and the expected scale $1/b$, independent of how large $b$ is. The constants are existential. The power and exponent weaken with $J$, and the present dependence covers only a sufficiently small multiple of $\log b$ steps. Compare the [fixed-window proof](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/poincare.md) and [graded argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/graded.md) for a different family of patch observations. Their interchange of two replicas and subsequent interpolation are useful precedents. Here the simultaneous exponential energy estimate and the use of raw compact links for the interpolation avoid a worst-case exponential loss in $b$.

## 2. Proof

Use the fixed-degree factorization with polynomial parameter $M$ in [the exchange proof](WILSON_FIXED_RANGE_EXCHANGE.md). The lower bound $b\ge M^{1000}$ can be included in $P$. At fixed data, (4) of that proof bounds the variance by the sum over candidate components $C$ of
$$
           2\,\mathbb E[\mathbf1_{E_C}(f(U)-f(W))^2\mid D] ,
$$
where $W$ redraws the interior $B_C$ given the actual exterior. For each such list use the paths in [the raw comparison](WILSON_RAW_BRIDGE_COSTS.md#2-paths-and-their-density-cost). The first field makes $|B_C|$ one-link changes. Cauchy on the concatenated path gives
$$
 (f(U)-f(W))^2\le |B_C|\sum_{e\in B_C}|L_e|^2
                          \int_0^1 |\nabla_e f(U_{e,t})|^2\,dt .
$$
The shortest geodesic logarithm $L_e$ is the one in the raw comparison, and $U_{e,t}$ is the first member at that stage. Incorporating the component indicator and projecting the intermediate densities gives the weights
$$
             W_e=2\sum_{C:e\in B_C}|B_C|\int_0^1 w_{C,e,t}\,dt .        \tag{2}
$$
All changes of density are conditional on the same data. Equivalently, insert an arbitrary nonnegative function of $D$ before integration. This proves the first inequality in (1) almost surely. One may take a common conull set by a countable dense family in the $C^1$ norm on the compact group product, using finiteness of the conditional integrals of the weights. The cases of readings depending on the data then follow pointwise.

Only a bounded number of initial tiles can be within distance $l$ of $e$. Connected sets of $k$ tiles containing any one of them number at most $(2+D_*)^{2k}$. Each $|B_C|\le M^{24} k$. Put $p=1+M^{-100}$. From [the density estimate (4)](WILSON_RAW_BRIDGE_COSTS.md#3-projected-density-of-an-intermediate-link-change) and [the component estimate (2)](WILSON_FIXED_RANGE_EXCHANGE.md#3-component-probability),
$$
 \|W_e\|_p\le \frac{C M^{25}}{b}
 \left(1+\sum_{k\ge2} k(2+D_*)^{2k}
                 e^{-(A_0-1)k/(3p)}\right)\le \frac{C' M^{25}}{b}.
$$
This uses the trivial event bound for singletons. The series has an absolute upper bound by the choice of $A_0$ and $p\le2$. Increase $P$ once more and decrease the moment exponent to obtain (1).

## 3. Original links and a useful limitation

In particular Hölder gives
$$
   \mathbb E\operatorname{Var}(f\mid D)
            \le\frac{P}{b}\sum_{e\notin F}
                        \|\ |\nabla_e f|\ \|_{2(P+1)}^2              \tag{3}
$$
on the section. This still asks for higher integrability of the gradients.

For $F$ empty, let $f$ instead be a smooth function of the original integrated links, invariant under the internal vertex rotations fixing the final vertices. A gauge-invariant reading of the finest field alone is an example. Pull it to the section. For each section link, varying it at fixed rotations changes just its original counterpart by an isometry of $SU(2)$. The link gradient norm on that orbit is therefore the same as on the section. The independent rotations carry no variance of this reading. Thus (1) and (3) hold for this class in the original variables as well, using the lifted weights for the nontree links and zero on tree links. When $f$ depends on the finest field alone, condition the lifted weights on that field in the **averaged** inequality. This gives weights of that field alone with the same moment bound by Jensen.

An arbitrary reading before gauge fixing cannot satisfy this conclusion at scale $1/b$. For instance an original link with two distinct endpoints and an internal endpoint has Haar marginal given $V$ by vertex rotation invariance. Its real part has variance $1/4$ and gradient norm at most one. A weight with expectation $P/b$ on this single link would contradict that variance for fixed $N$ and $b$ large. There is an additional rotation contribution for such tests.

Finally, even with the moment improvement, (1) controls the first term in
$$
 \operatorname{Var} f=\mathbb E\operatorname{Var}(f\mid V)
                             +\operatorname{Var}(\mathbb E[f\mid V]).
$$
Neither the second term nor a uniform bound on the amplification of the required gradient moments through order-$b$ steps follows. The result concerns the weak-coupling part of the problem.

