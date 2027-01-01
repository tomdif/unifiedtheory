# Thermal pressure and information through a closed shell from one reference cube

28 December 2026 · Conditional proof for review · [Exact coupling lemma](WILSON_EXACT_LOCAL_DISCLOSURE.md) · [Earlier pressure induction](WILSON_CUBE_PRESSURE_INDUCTION.md) · [Use for a gap criterion](WILSON_REFERENCE_PATCH_GAP.md)

## 1. Hypotheses and conclusion

Take one $r\ge64$ divisible by 16, $H=rD_N$ ticks with $D_N$ ticks per physical unit. Use the isotropic four-dimensional $SU(2)$ Wilson law at the same fine coefficient on all the boxes at each depth. We use these inputs on the **single periodic $H^4$ cube**.

* Use the [two joint experiments](WILSON_REVERSIBLE_POSTERIOR_MAP.md#1-two-experiments) on the whole cube for all sufficiently high $h<N$, at a fixed read radius $\delta<.0005$ in physical units. Require the TV error $C_r \exp(-c D_h/b_h^{80})$ with $b_i=B+\xi\log D_i$. Include the joint fine field, uniforms and coarse field in the comparison. Require the local implementations and the last forward product noise bound in [the local message argument](WILSON_LOCAL_CUT_MESSAGES.md#3-sending-indices-instead-of-continuous-data).
* Use its schedule assumptions, in particular the one-step overshoot $D_h\le X^2$ when first reaching $D_h\ge X$ for large $X$, and $b_{h+1}\le C(1+\log D_h)$. Use the ordinary fine coefficient $O(1+\log D_N)$ for the direct bare comparison.

These are substantive assumptions. This deduction needs neither a matching theorem on products of cubes nor a sampled history at larger periods. For even spatial periods $L_i\ge H$ and integer clock $t\ge H$, write $Z_L(t)$ for the trace in Perron units and $F$ for log partition above bulk in the common Haar convention. Then
$$
  \boxed{\displaystyle
        \log Z_L(t)\le C_r\prod_i(L_i/H),\qquad
        0\le F(L,t)\le C'_r(t/H)\prod_i(L_i/H) .}                   \tag{1}
$$
For even ambient periods each at least $\max(H,4(R+4)D_N)$ take all outgoing fine links in the physical cube $Q_R$ of maximum radius $R$ and those outside $Q_{R+4}$. Then
$$
       \boxed{\displaystyle
        I(U_{Q_R};U_{Q_{R+4}^c})\le C_r(1+R)^3 .}                  \tag{2}
$$
The short separation 4 is convenient here. [S17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md#1-cutting-to-two-shells) gives a forward estimate of this order and also a reverse estimate using the ambient history. Here we prove only the forward estimate, using a local comparison to one reference size. Constants in (1)–(2) need not be small. No decay of thermal pressure at a gap rate follows.

## 2. A local trial on the actual field

Suppose a block of side $H/2$ about the patch in an ambient torus, with all internal links, has likelihood $\Lambda$ relative to the corresponding restriction of the reference cube. Use a shift of the center by at most a tick if necessary. Assume the actual block law $\rho$ satisfies
$$
              \rho\{\log\Lambda>b\}\le C_0 e^{-b/16} .              \tag{3}
$$
The likelihood is a function of the collar only, by integrating the plaquette factors outside. Use a collar of several fine ticks, far from every patch operation. The ambient exterior conditional law also uses only this collar.

For one patch with center $z$ the changed outputs will lie in $Q_{.80}(z)$. Take $A$ to be any unchanged distant links. If $S$ is a known set of sites (all outgoing links there), we can add the core $Q_{.65}(z)$ and keep all of $S$ outside the write set. Inside the write set keep old sites whose $.005$ neighborhood is in $S$. Denote the resulting deterministic set by $S'$. Then
$$
                       I(A;U_{S'})\le I(A;U_S)+C .                 \tag{4}
$$
The constant may depend on $C_0$ and the fixed reference data only.

To prove this, put $v=v_0+\log(j+1)$ at trial $j$ of the [coupling lemma](WILSON_EXACT_LOCAL_DISCLOSURE.md), and choose the first $D_h\ge v^2$. First suppose $h<N$. Then $D_h\le v^4$. In experiment $\mathsf B$ on the reference cube, use the [local update](WILSON_LOCAL_CUT_MESSAGES.md#2-refreshing-one-neighborhood). Generate the coarse field $Y$ and recovered uniforms, refresh the uniforms in $Q_{.75}(z)$ independently, and write the regenerated fine outputs only on $Q_{.80}(z)$. Use a joint proposal of the list of $Y$ in $Q_{.85}(z)$, conditional on the preceding inputs and tags, with product Haar density bounded by
$$
              M=\exp(C b_{h+1}(1+D_h)^4).
$$
Send the accepting index with cap $\lceil M e^{v}\rceil$ and a separate failure symbol. Use the first proposal on failure. This is an independent tape before selection, including all proposals and fresh sampling randomness. The cap costs at most $\exp(-e^v)$ in TV. The decoder knows the new core from the tape and message. In an old retained part inside the write set the required recovered uniforms and forward computations use the known old values within $2\delta$ and the tape, substituting the transmitted proposals directly at requested list locations. As in [the overlap proof](WILSON_LOCAL_CUT_MESSAGES.md#4-overlaps-and-parallel-readings), no old values outside the erosion margin are needed to reconstruct those uniforms. This holds even on failure. One tick of rounding is harmless at sufficiently fine mesh.

In experiment $\mathsf A$ perform the same refresh without a proposal cap. The old and new **whole fields** are conditionally iid given $Y$ and the unrefreshed uniforms. Indeed the fine field is the local reconstruction, and every value outside the write set is unchanged under regeneration. Thus this trial has a symmetric pair law with nonnegative quadratic form. The joint comparison of the two experiments, including the original field, places the actual reference trial within
$$
              \eta=C_r e^{-c D_h/b_h^{80}}+\exp(-e^v)
$$
of this ideal pair in TV. In this comparison use the uncapped forward noise first, then couple the capped procedure to it. It is essential to compare **pairs**, not just the two individual marginals.

Restrict both pairs to the block. Reweight by the same collar function $\Lambda\mathbf1_{\{\Lambda\le e^{100v}\}}$, and attach a common exterior sampled from the actual conditional given that collar. The real trial is local inside the block, so its weighted measure is exactly the ambient trial restricted by the likelihood cutoff. The ideal weighted measure is still a mixture of iid pairs up to its total mass. Indeed the common collar is determined by the conditioning data and the common exterior can be included in them. Normalize just this ideal measure. Its mass differs from one by at most $C_0e^{-100v/16}+e^{100v}\eta$. Hence the actual trial, without a cutoff, is within twice that bound of the normalized ideal pair. This is at most $1/[100(j+1)^2]$ for large fixed $v_0$, since $D_h/b_h^{80}\ge c v^2/(1+\log v)^{80}$. The logarithm of the alphabet size is polynomial in $v$.

If the level is missing or $h=N$, then $D_N\le v^4$. Propose **all** fine links of the write set from product Haar, with the exact conditional density given the exterior. It is bounded by $\exp(C(1+\log D_N)(1+D_N)^4)$ by counting incident plaquettes. Use the same capped rejection construction with this envelope. The uncapped trial is already conditionally iid given the unchanged part. Every written site is decodable, and the alphabet and error bounds still hold. Applying the coupling lemma proves (4). In particular no limit in $N$ was exchanged with summation of the trial costs.

## 3. Covering a cut or a shell

Apply (4) successively, starting with no known sites. Order the centers by the parities of the four integer coordinates on a unit grid. For a periodic direction use an even number of evenly spaced centers, rounded to ticks, giving spacing between $.98$ and $1.02$ for sufficiently fine mesh. Indeed the physical period is at least 64 and the number may be chosen within one of that period. Use circular parity there. For a nonperiodic grid use exact unit spacing. Same-class write sets have separation greater than $.01$, since center separations are at least $1.96$. At the end of a class all its cores are known. Previously known sets lose at most $.005$ in width per class, since the individual erosion tests take place only inside the separated write sets. Thus each core retains at least $.65-15(.005)=.575$ in radius. Each step uses the **true law** on both sides of (4).

On a time cut use the three periodic coordinate grids, and take $A$ to be the full antipodal cut on the clock $H$. The final known region includes the cut, since the nearest center is at distance at most $.51$. The number of operations is at most $C_r\prod_i(L_i/H)$. Hence whenever (3) holds at this geometry,
$$
      \log Z_L(H)\ \le I(X_0;X_{H/2})\le C\prod_i(L_i/H).             \tag{5}
$$
The first inequality is the [opposite-cut affinity bound](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates), using the true ordinary transfer.

For a closed shell take $A=U_{Q_R}$ and all integer grid centers whose maximum radius about the specified origin differs from $R+2$ by at most $.60$. The center grid can be based at the nearest fine site to that origin. There are at most $C(1+R)^3$ centers, all write sets miss $Q_R$, and every site within four fine steps of the surface of radius $R+2$ is within $.51$ of one of these centers at sufficiently fine mesh. The known links therefore include a separator for $A$ and the exterior of $Q_{R+4}$ by bare plaquette locality. Data processing gives (2) once (3) holds.

## 4. Closing the pressure induction without a product hypothesis

Prove (5) for all even spatial periods at least $H$, by the number $k$ strictly exceeding $H$. At $k=0$ the block likelihood is one. At $k>0$ first prove (3) for any local block in this geometry with clock $H$.

Use [the reflection construction](WILSON_LOCAL_RECTANGLE_COPIES.md#2-copying-the-mark-before-splitting-the-torus) on just the $k$ enlarged axes. Put $V=\prod_i(L_i/H)$. Reflect a block mark $0\le f\le1$ to $n$ disjoint copies with $V/2^k\le n\le V$ and gaps at least $H/2$ along those axes. The expectation of the product is at least $(\rho f)^n$. Now split each enlarged axis into independent $H$ rings by [the simultaneous interval bound](WILSON_INDEPENDENT_CUBE_COMPARISON.md#1-cutting-more-than-one-interval-at-once), leaving the axes already of length $H$ intact. At each split all numerator traces have clocks at least $H$. Reading that axis as time, there are **at most $k-1$ enlarged transverse periods**. By induction and trace monotonicity the log cost per occupied interval is at most $C_{k-1}$ times the product of the remaining transverse ratios. The number of intervals across copies is bounded by the product of the processed ratios including this one. The log cost per split is therefore at most $C_{k-1} V$, with the denominators dropped. At the end the $n$ reflected marks are on independent actual reference cubes. Consequently
$$
            (\rho f)^n\le e^{k C_{k-1} V}(\sigma f)^{n/2^k},
$$
where $\sigma$ is the reference restriction. Take the $n$th root and use $\sigma\{\Lambda>e^b\}\le e^{-b}$. This proves (3) for $b\ge0$, with constants independent of $L,N$. Now (5) follows by the preceding section. Only the **ordinary** product of independent ring integrals was used, with no local map on a product required.

By monotonicity this proves the first line of (1) for all $t\ge H$. Double the periods of $H^4$ successively as in [the pressure calculation](WILSON_CUBE_PRESSURE_INDUCTION.md#4-removing-the-extra-power-of-volume). At scale $d=2^j H$ the decrease in log partition per site for one doubling is at most $\log Z_L(d)/(d\prod_iL_i)\le C_r2^{-j}H^{-4}$. Sum in $j$ and use pressure monotonicity to get the other assertion of (1). Now [the four-axis block comparison](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) with reference $H^4$ gives (3) on all even ambient periods at least $H$, proving (2).

This procedure gives a thermal bound and a finite information cost per patch. Neither estimate asserts a strict contraction of the predictions carried by different patches. [The separate dynamical test](WILSON_REFERENCE_PATCH_GAP.md) addresses that issue.

