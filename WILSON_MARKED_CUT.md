# The common Wilson slab and two pressure tests

1 January 2027 · [Lean sources](external/yang_mills/ThreeReadings/) · [Replay](WILSON_PHASE_TRANSFER.md#reproduction) · [Audit](data/wilson_phase_transfer_lean_432.txt)

**The mass gap remains open.** The finite insertion identities are now proved. Given a reconstructed Wilson family, either one of the two estimates below would give a positive mass gap for it. Neither estimate has been established along the refining four-dimensional Wilson trajectory.

The [earlier construction record](data/yang_mills_external_verification.json) concerns a [separate endpoint](external/yang_mills/Constructed.lean) at the same pinned revision. The present replay takes a record of type `YM.Spec.Final C f S` as input. It does not rebuild that endpoint or identify the full Millennium problem with this interface. The [joint dependency check](data/wilson_phase_transfer_axioms_432.txt) covers 630 named theorems across 92 Lean modules. Both tests must use the actual family $C$ and retained extraction $f$ for which a gap is wanted.

## One slab for every fixed finite set of delays

[WilsonAutomaticCut](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) proves `moment_cut`, `automatic_cut` and `automatic_glue` from the cutoff law `C.Makes`. The latter is supplied by `F.room.cutoff`. This discharges the extra hypothesis in [WilsonCut](external/yang_mills/ThreeReadings/WilsonCut.lean).

1. Fix a future word $w$. Put its centers strictly inside the time interval $(0,W)$ with $W$ a positive integer. The [one-point bumps](external/yang_mills/ThreeReadings/WilsonLocalBump.lean) and [product windows](external/yang_mills/ThreeReadings/WilsonProductWindow.lean) are normalized with respect to the configuration space measure and eventually stay away from collisions. The [finite sums](external/yang_mills/ThreeReadings/WilsonPlant.lean) factor on one lattice field, including for the empty word.
2. Translate the whole pair at delay $n$ by $n/2$. Its negative copy is now fixed and its positive copy moves through $n$ physical units. This [choice of windows](external/yang_mills/ThreeReadings/WilsonPlantPatterns.lean) eliminates any need for half-ticks. The [support](external/yang_mills/ThreeReadings/WilsonWordSupport.lean) and [symmetry](external/yang_mills/ThreeReadings/WilsonWordSymmetry.lean) proofs put the observable in the first $DW$ time slices and justify exact integer shifts and reflection despite periodic wrapping. Here $D$ counts ticks per physical unit.
3. At each finite quadrature, cut the cyclic path at time $-DW$. Its letters consist of two successive spatial slices and an intervening temporal field. [Decoding](external/yang_mills/ThreeReadings/WilsonPathField.lean) a reversed letter exchanges the slices and inverts the time link starting one tick earlier. [Locality](external/yang_mills/ThreeReadings/WilsonPathLocal.lean) makes the arbitrary continuation of a decoded slab immaterial. [The two products](external/yang_mills/ThreeReadings/WilsonObserved.lean) therefore use one function on open paths.
4. [Matrix units](external/yang_mills/ThreeReadings/WilsonPathAlgebra.lean) enforce the shared endpoints. [Taking the trace](external/yang_mills/ThreeReadings/WilsonPathTrace.lean) closes the path and [reflection](external/yang_mills/ThreeReadings/WilsonPathJoin.lean) gives an adjoint. The [native quadrature](external/yang_mills/ThreeReadings/WilsonNativePaths.lean) and [exact slab identity](external/yang_mills/ThreeReadings/WilsonExactSlab.lean) realize this as an actual Wilson measurement.

For physical period $P$, physical-unit transfer $Q$, and one insertion $A$, the pair numerator is
$$
  \operatorname{Re}\operatorname{Tr}(A^* Q^n A Q^{P-2W-n}).
$$
The four-copy numerator is $\operatorname{Tr}((A^*A)^2 Q^{P-4W})$. Both denominators are $\operatorname{Tr}(Q^P)$. The proof works for a signed Hermitian spectrum including zero modes.

[WilsonMomentWindow](external/yang_mills/ThreeReadings/WilsonMomentWindow.lean) proves that for each word a single finite $M_w$ suffices for the repeated norm. Given any finite order $K$ and tolerance, eventually on the ordered tail and then at all sufficiently accurate quadratures, one marked matrix with norm at most $M_w$ gives all the first $K+1$ readings within that tolerance of
$$
    \left\| E(1/2)^n v_w \right\|^2,\qquad 0\le n\le K .
$$
The regulator thresholds may depend on $K$ and the tolerance. The quadrature limit is taken at fixed mesh, then the mesh is refined at fixed period, then the period grows, and finally the tests localize. This gives no uniform approximation for $K$ growing with the cutoff.

## Test 1. A clock that can depend on the mesh

Fix a certified row $(H,q)$ from [WilsonBoxScale](external/yang_mills/ThreeReadings/WilsonBoxScale.lean), a positive integer $R$ and an integer $k\ge0$. At each retained period and mesh, write $Z$ for the ordinary probability-Haar partition with the bare coefficient of that measurement on every box. Here the arguments of $Z$ count **ticks**. The test is
$$
 \exists m\in\mathbb N_{>0},\quad
 m\,2^k\le RD,\qquad
 \ell(m)=2\log Z(4m,4m,4m,2m)-\log Z(4m,4m,4m,4m)<H .
$$
Require this at arbitrarily late retained periods and, at each of those, arbitrarily late retained meshes. The clock $2m$ can change at every such pair. It need not divide any period. The case $k=0,m=RD$ recovers the [fixed rectangle test](WILSON_RECT_PRESSURE.md).

[WilsonFlexibleClock](external/yang_mills/ThreeReadings/WilsonFlexibleClock.lean) proves for every fixed regulator that $\ell(m)<H$ and $m2^i\le t$ imply
$$
 \ell(t)\le 2 q^{2^i}.
$$
Bracket $t$ by two consecutive doublings of $m$. Stop the transverse enlargements at the actual cube of side $4t$. Monotonicity of the tail at that geometry and $\log(1+u)\le u$ give the bound. The statement passes to Haar on each box. Taking $t=RD2^j$ gives $\ell(t)\le 2(q^{2^k})^{2^j}$. The constant 2 can be absorbed for every strictly smaller exponential rate. Continuity gives the endpoint.

[WilsonFlexibleGap](external/yang_mills/ThreeReadings/WilsonFlexibleGap.lean) gives the designated gap and a nonzero excitation for a simple group, and the same mass floor in every attached phase,
$$
 a=\frac{2^k[-\log q]}{2R}.
$$
The [44-step extension](WILSON_PACE.md) proves that $m\ge6400$ and $\ell(m)<0.052$ suffice with the same ordered quantifiers. The resulting mass is $2^k[-\log(0.0002184)]/(208R)$. A [finite evaluation with explicit error](WILSON_ROW_CUTOFF.md) reduces the defining $SU(2)$ comparison to a rational ratio at each pair, subject to a certified coefficient enclosure. Its value remains to be controlled on the trajectory.

For example, $H=16/700$ admits $q=0.997$. This is a conditional bound, with no claimed value of $R$ for which the premise holds.

[WilsonFlexibleFloor](external/yang_mills/ThreeReadings/WilsonFlexibleFloor.lean) gives the converse restriction. For every nonzero spectral support point of mass $M$, eventually in retained periods and then eventually in their meshes,
$$
 \ell(m)\ge H e^{-2RM/2^k}\qquad\text{simultaneously for all }m2^k\le RD.
$$
If $M<a$, the full threshold $\ell(m)\ge H$ holds throughout this range. For a given simple-group final record the positive-energy support theorem supplies some finite spectral point. Choosing $k$ large enough then excludes crossings at arbitrarily short physical durations. In a gapless theory the full threshold would hold up to **each** fixed physical ceiling, with a tail depending on the ceiling.

## Test 2. Three cylinders at one spatial volume

Here $Z(s)$ uses **physical units**. Keep each spatial side equal to the actual measurement period $P$, and use $sD$ time ticks. For an integer $d>0$ put
$$
 V(P,d)=1-\frac{Z(P+2d)^2}{Z(P)Z(P+4d)}.
$$
This expression cancels any common factor of the form $A e^{Bs}$ in $Z(s)$. In particular it permits a cluster of leading transfer values with arbitrary multiplicity. The bare coefficient and link measure must still agree on the three cylinders.

[WilsonCylinderGap](external/yang_mills/ThreeReadings/WilsonCylinderGap.lean) proves the following implication. Fix $a>0$. For each $0<E<a$, suppose that at arbitrarily late retained periods, on arbitrarily late meshes at that period, **some** positive integer $d$ satisfies
$$
 V(P,d)\le e^{-EP}.
$$
Then the mass floor is $a$, with an excitation for a simple group, and the same gap in every attached phase. [WilsonCylinderFloor](external/yang_mills/ThreeReadings/WilsonCylinderFloor.lean) proves that a nonzero support point of mass $M$ forces $V(P,d)>e^{-EP}$ for every $E>M$ on a late tail, simultaneously in all $d>0$. No conclusion at $E=M$ is needed.

**The smallest integer offset suffices.** [WilsonCylinderOffsets](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean) proves that $V(P,d)$ increases weakly with $d$. In the finite quadrature $z(s+1)/z(s)$ increases by nonnegativity of the same residual at offset one. At $i=p+d$ and $j=p+2d$,
$$
 \left(\frac{z(i+1)}{z(i)}\right)^2
 \le \frac{z(j+1)}{z(j)}\frac{z(j+2)}{z(j+1)}
 =\frac{z(j+2)}{z(j)} .
$$
This gives monotonicity of the residual, which passes to Haar at fixed spatial side. Hence the allowed choice of $d$ in the test is equivalent to $d=1$. The theorem `three_cylinder_gap` uses precisely the three physical lengths $P,P+2,P+4$.

**Finite proof.** Put $p=P/2$. For eigenvalues $x_i$ of the physical-unit transfer normalized by a common eigenvalue of largest modulus, define $z(s)=\sum_i(x_i^2)^s$, $\pi_i=(x_i^2)^p/z(p)$, and $c=z(p+d)/z(p+2d)$. [WilsonCylinderVariance](external/yang_mills/ThreeReadings/WilsonCylinderVariance.lean) identifies the quadrature residual as
$$
 V_{\rm fin}=\sum_i \pi_i\big(1-c(x_i^2)^d\big)^2.
$$
The common spectral normalization cancels. Let $D(n)$ be the first forward loss of the marked readings and $B$ their repeated norm. For $0<q<1$, [WilsonCylinderEdge](external/yang_mills/ThreeReadings/WilsonCylinderEdge.lean) proves
$$
 D(1)-qD(0)\le (1+q^{-p})\sqrt{V_{\rm fin}}\,B.
$$
Indeed only ratios $r=x_i/x_j$ strictly between $q$ and $1$ have a positive coefficient $(1-r)(r-q)$. On these edges $\sqrt{\pi_j}\le q^{-p}\sqrt{\pi_i}$ and
$$
 1-r\le 1-r^{2d}
 \le |1-c(x_i^2)^d|+|1-c(x_j^2)^d|.
$$
Use Cauchy–Schwarz once on each marginal and the [four-copy estimates](external/yang_mills/ThreeReadings/WilsonFourth.lean). This argument avoids having to isolate the leading eigenvalue.

[WilsonCylinderHaar](external/yang_mills/ThreeReadings/WilsonCylinderHaar.lean) passes the residual to Haar. For $e^{-a}<q<1$, choose $E<a$ with $e^{-E}<q$. The bound then costs at most $M_w(e^{-Ep}+(e^{-E}/q)^p)$ in the limit, which tends to zero. The word comparison holds for every such $q$, hence at the endpoint by continuity. The [phase argument](WILSON_PHASE_TRANSFER.md) transfers this to the designated field.

The [multi-level version](WILSON_HANKEL_CYLINDERS.md) is an analytic draft. The checked case above corresponds to one fitted level, $t=P$ and integer offset $d$. The draft's general clock choices, multiple levels and quantitative constants are outside the audit.

## From the first test to the second

[The direct cylinder proof](WILSON_CYLINDER_DIRECT.md) verifies that $\ell(m)<H$ implies
$$
 V(P,d)\le q^{PD/(2m)}\quad(PD\ge4m)
$$
for every offset. The spatial size, mesh and bare coefficient in this bound are the ones used for the cylinder. The [first rectangle calculation](external/yang_mills/ThreeReadings/WilsonCrossBox.lean) supplies this hypothesis for $m=1$ when $|\beta|\le1/3700$ on the wide row and $|\beta|\le1/5500$ on the fast row. [The fixed clock obstruction](external/yang_mills/ThreeReadings/WilsonCrossFloor.lean) excludes this interval eventually for a simple group with a final record.

## What to estimate next

The essential unresolved issue is uniformity as $D$ grows. One can target a single threshold crossing before a fixed physical deadline, or a small curvature of the log partition on the actual measurement cylinders. These are alternative sufficient conditions. A fixed atom count, one mesh or an upper bound on the stiffness of a single block does not verify either one. The [conditional star calculation](WILSON_PINNED_SAVING_AUDIT.md#7-uniform-saving-with-fluctuating-exterior-links-and-a-periodic-comparison) and [comparison across scales](WILSON_RECT_FLOW_AUDIT.md) quantify two obstacles to using a local saving for this purpose. Those calculations are outside the Lean audit.
