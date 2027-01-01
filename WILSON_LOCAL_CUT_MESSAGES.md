# Transmitting a fine cut with finitely many local messages

28 December 2026 · Conditional Wilson estimate for review · [Block comparison](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md) · [Posterior map](WILSON_REVERSIBLE_POSTERIOR_MAP.md) · [Binary application](WILSON_FINITE_BAND_PERSISTENCE.md)

## 1. What is transmitted

Take the rounded rectangle of [the block estimate §2](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md#2-comparing-a-small-box-on-a-rounded-rectangle) with time period $tn$ and physical width tending to $r$. Use the same single-cube history assumptions as in [the repair argument](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs). Only the local forward history, final forward noise bound and [two-way comparison](WILSON_REVERSIBLE_POSTERIOR_MAP.md#1-two-experiments) on the actual $r$ cube are needed below. In particular there is no sampling assumption on a rounded rectangle. The single-cube estimates themselves still require justification on the desired trajectory.

Fix $0<R<r/100$, $\varepsilon>0$ and a time cut. For all sufficiently fine meshes there is an experiment with the following properties.

* Draw a random tape $u$ independently of the field. There are at most $J=O(s(r/R)^3)$ spatial centers at this time. At each center send a symbol from a fixed finite alphabet depending only on the tape and the original links within physical maximum distance $R$ of the center. For fixed tape these are deterministic, parallel readings. The alphabet size can be bounded independently of the fine depth at fixed $s,t,R,\varepsilon$ and history data.
* From the symbols and tape alone generate a complete spatial cut $\widehat X$. Neither readings nor decoder require a subsequent event on the cut to be specified.
* Write $X$ for the actual cut, $E$ for the entire field outside the time band of physical radius $R$, and $\mu$ for the actual periodic law. Then
$$
           \|\mathcal L(E,\widehat X)-\mathcal L(E,X)\|_{\rm TV}
                    \le\varepsilon .                              \tag{1}
$$
In fact this is implemented by a kernel fixing $E$ with $\|\mu L-\mu\|_{\rm TV}\le\varepsilon$ on **full fields**. The estimate averages over the tape. It does not assert agreement with the original cut in a typical sample. The maps, including the tape space, may depend on the mesh.

## 2. Refreshing one neighborhood

For clarity use $a=R/100$ and $0<\delta<a/1000$. At a center embed a block of side $r/16$ as in the block comparison. Ticks per physical length are $D_N$, and the block fits even for $s=1/4$. On the reference cube let $Y=U_h$, $h<N$ fixed sufficiently high, and use the two experiments with read radius $\delta$. Allow room in this radius for a lattice tick, for instance by first using $\delta/2$ and increasing $h$. The joint laws of $(U,Y,\omega)$ differ by at most
$$
            \eta_h=C_\delta(1+r)^4\exp(-c_\delta D_h/b_h^{80}).
$$
In experiment $\mathsf A$ the uniforms $\omega$ are product independent of $Y$ and $U=\Psi(Y,\omega)$. In $\mathsf B$, $U$ is the true cube and the other two variables are read from it by the forward sampling and recovery procedure.

Start with experiment $\mathsf B$. Replace the uniform entries at distance at most $.75a$ by fresh ones. Write the result of $\Psi$ only at distances at most $.80a$, copying the original field everywhere else. With $\mathsf A$ in place of $\mathsf B$ this procedure preserves the fine marginal of $\mathsf A$ exactly. Indeed all other fine outputs are unchanged by the uniform replacement. By contraction and the triangle inequality, the law of the modified true cube is within $2\eta_h$ of its original law. The procedure reads only inside the block, with all changes far from its collar.

Use the identical local operation on the rectangle. Its block marginal has likelihood $\Lambda$ against that of the reference cube. The collar and all exterior links are unchanged, and the conditional exterior sampler uses just the collar. On $\{\Lambda\le e^b\}$ the difference of integrals of any $[0,1]$ test before and after is at most $2e^b\eta_h$. To see this, first integrate the rectangle exterior given the collar. Multiply the resulting block test by $\Lambda\mathbf1_{\{\Lambda\le e^b\}}$, which is unchanged as a multiplier by the operation. Apply the cube bound divided by the maximum multiplier. The remaining mass is at most $e^{C-b/64}$ by [the likelihood estimate](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md). Altogether the one-step TV cost is at most
$$
                          2 e^b\eta_h + e^{C-b/64}.                 \tag{2}
$$
This only compares the true starting law with its image. For a succession of kernels $L_i$ use $\|\mu L_1\cdots L_j-\mu\|_{\rm TV}\le\sum_i\|\mu L_i-\mu\|_{\rm TV}$ by telescoping and contraction. No comparison on a tilted conditional law is needed.

## 3. Sending indices instead of continuous data

The tape includes all sampling randomness, with independent portions for the different operations. In each operation let $\mathcal Y$ be the list of all $Y$ entries within $.85a$ of the center. Its length $p$ is at most $C_1(1+aD_h)^4$. Conditional on the input and tags of the last forward step generating $Y$, these links have a product density against Haar bounded by
$$
                       M=\exp(C_2 b_{h+1} p)
$$
by [the last noise estimate](WILSON_COUPLED_REFINEMENT.md#2-preparing-the-three-sources). Use a uniform upper bound for $M$ over the permitted choices at fixed $h$. Equivalently it suffices to assume this bound and the local implementation of this last step. This is a kernel bound, so it is usable in the rectangle as well. Use fresh independent proposals from product Haar on this list, and uniform acceptance draws, all on the tape. Accept a proposal with probability its conditional density divided by $M$. Send its first accepted index, with a cap $K$ and one extra symbol for failure. Use the first proposal on failure. The additional TV cost is at most $e^{-K/M}$ by coupling with the uncapped algorithm. Keep the local realization for all other forward draws. In particular the recovery of $\omega$ in experiment $\mathsf B$ uses raw parent and output data and its own independent uniforms, not the random numbers used to sample $Y$.

Choose a common upper bound $J$ on the number of operations, $\varepsilon\le1$, then for example
$$
 b=64(C+\log(3J/\varepsilon)),\qquad
 2e^b\eta_h\le\varepsilon/(3J),\qquad
 K=\lceil M\log(3J/\varepsilon)\rceil .
$$
Use the maximum list bound for $M$ and pad unused symbols. The parameters are fixed before the final mesh limit. This is a bound on the alphabet. Neither drawing the tape nor evaluating a map is required to have bounded computational cost.

## 4. Overlaps and parallel readings

On each of the three spatial circles use an even number of almost equally spaced centers, separation between $.98a$ and $1.02a$, rounding to fine sites. This is possible since the periods exceed $1000a$ eventually. Use the eight classes of the three index parities. Centers in a class are separated by at least $1.96a$. Run §2–3 in this order of classes. Each update writes only inside $.80a$ and reads within $.90a$, including the last joint proposal step. Thus updates in one class use disjoint data. The entire dependence of any sent symbol on the original field lies within $16a<R$ of its center, by following the reads backwards through at most eight classes. For fixed tape each center could compute this dependence separately. The joint proposals may depend on inputs across the small neighborhood, which is why this larger read radius is used.

We verify exact decodability even at overlaps. Keep a set of locations on which the decoder knows the current fine field. Initially it is empty. On passing a class, retain the old set eroded by $.01a$ and add all cores of radius $.65a$ of this class. The decoder knows the new values there.

1. On a core every uniform read by $\Psi$ is fresh and known from the tape. The $Y$ arguments are known from the proposal index, including on failure.
2. At an eroded old site outside the write set keep the old value. At such a site inside the write set the $Y$ arguments are again on the list. For a retained uniform read by $\Psi$, compute its recovery from the old fine data within $2\delta$ of the site and the tape. Whenever this local computation needs one of the jointly proposed $Y$ links use its transmitted value directly. This substitution avoids querying the whole neighborhood to decide acceptance again. All other reads follow the original deterministic locality bounds. Since $2\delta<.01a$ all required old links are known.

Every cut site has maximum distance at most $.51a$ to a center and loses at most $7(.01a)$ after that class, proving the assertion. Distances use link base points. There is slack for endpoints and rounding. The outgoing spatial links give the complete target cut. The sum of (2) and the capped costs proves (1).

A separate benefit of this construction is that one can repeat **the same finite-valued local readings** on other time bands with a shared tape. The TV comparison only permits fresh randomness for each operation in the telescoping argument. The [two-ring proof](WILSON_FINITE_BAND_PERSISTENCE.md) justifies sharing the tape in the final measurement by a separate spectral argument.

