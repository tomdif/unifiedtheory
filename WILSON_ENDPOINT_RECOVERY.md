# A six-cube test at heat-kernel coupling 0.968 after the endpoint correction

26 December 2026 (New York) · Fixed-lattice proof for review · [Corrected audit](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE172_MH3X_AND_OPENAI_329_332.md) · [Cubic replay](scripts/wilson_endpoint_recovery.py) · [Results](data/wilson_endpoint_recovery.json) · [Lean checks](UnifiedTheory/Audit/WilsonPressureProgram.lean) · [Growth](WILSON_PRESSURE_GROWTH.md)

## 1. Statement and dependencies

Take the isotropic four-dimensional $SU(2)$ lattice with plaquette character coefficients $(j+1)\exp(-j(j+2)/(2b))$, $j=0,1,\ldots$, at the single value $b=121/125$. Use all electric sectors. With the corrected finite-family estimates of [MH3X](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3X_THERMAL_SLOPES_HK_RECORD_AND_ZERO_KL_DECIMATION.md) and [E172, Patch M3X-1C-A](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE172_MH3X_AND_OPENAI_329_332.md) the result is
$$
 \boxed{\quad U(4;6^3)<.01043,\qquad
 U(t;c)\le e^{-.0237 t}\quad (t\ge200,\quad 6\le c_i\le2t).\quad}  \tag{1}
$$
Consequently the lattice transfer gap is at least $.0237$ on all spatial periods at least six. This result uses a different sufficient threshold. The old conclusion $U(4;6^3)<.01020$ at this coupling remains unsupported by that calculation.

The heat kernel is positive, with a positive semidefinite convolution by the displayed coefficients. Spatial half densities and gauge projection give the ordinary positive transfer. Axis symmetry holds for the full rectangular partition functions. The [pressure comparison](WILSON_PRESSURE_PROGRAM.md) and [growth argument](WILSON_PRESSURE_GROWTH.md) therefore apply directly. The same two-insertion argument as in [the infinite-volume proof §3](WILSON_INFINITE_TRANSFER.md#3-passing-to-infinite-volume) gives the correlation bound with rate $.0237$ on weak local limits of even periodic cubes. This uses only positivity, continuous bounded local weights on each finite lattice and (1). No claim on continuum scaling follows.

## 2. Why the old test failed and what changes

The interpolated square estimate for the partition ratio integrates a bound over $0\le\theta\le1$. The derivative $Z'(1)$ and the physical marked-coordinate estimates require the upper estimate **at one**. We keep this correction. At $b=.968$ the corrected endpoint quantity is about $.132903018$ and the derivative allowance is about $.211420676$. In particular the original target $.01030$ incurs a right side exceeding that target.

Here is a general way to use an unsuccessful [cubic estimate](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split). Let $A$ be its target fourth moment. Suppose its hypotheses and directional polygon inequalities are verified for the actual compression scaled to squared Hilbert–Schmidt norm $A$, with final charge at most $R>A$. All trace caps are for unscaled columns. Then one has the sufficient implication
$$
                        B> R^2/A\quad\Longrightarrow\quad U_4<B.   \tag{2}
$$
Indeed, suppose $U_4\ge B$. Compress away from the same single direction and scale the actual compression to squared Hilbert–Schmidt norm $A$. By interlacing, the scaling factor $\alpha$ is at most $\sqrt{A/B}<1$. Use the same old directional inequalities, still with the original fourth-root ceiling $A^{1/4}$. Their hypotheses using $\sqrt\alpha\le1$ are unchanged. Every trace cost is now multiplied by $\alpha$, since each squared column reading has that factor. Each squared trace used in the flux sectors is multiplied by $\alpha^2$, which is at most $\alpha$. In particular for a family with prices $0\le r\le m$, total unscaled cap $T$ and marked cap $T_+$, the bound is $\alpha[rT+(m-r)T_+]$. Thus $A\le\alpha R\le\sqrt{A/B}R$, contradicting $AB>R^2$. This use of (2) requires nonnegative charges with the stated scaling. An arbitrary additive error independent of the compression would have to be separated.

For the row in E172 take $A=.01030$, $R=.01036262$, $B=.01043$. The exact surplus is
$$
                       AB-R^2=\frac{112766839}{2500000000000000}>0 .
$$
This already suffices. We can also verify the new cubic at its own target without using (2).

## 3. Direct check with the endpoint retained

For the same 66 vertices use $(p,r_6,r_8,r_{f8},r_{10})=(.0024,.0117,.0015,.0030,.0007)$. Changing $m$ and the target gives the following upper bounds rounded outwards.

| Target | $m$ | Right side | Outcome |
|---:|---:|---:|---|
| .01030 | .1385 | .010362620 | insufficient |
| .01043 | .1392 | .010407198 | sufficient |
| .01050 | .1396 | .010432671 | sufficient |

The [replay](scripts/wilson_endpoint_recovery.py) uses the corrected E172 worker with the original $d_1=D_{0,1}/\sqrt{1-D_{0,1}^2}$, serializes the single coupling test and replaces the proposed thresholds. The first stage and the integer arrays are recomputed with the audit's temporary C++ builds. The worker uses the same external class-II table at minimum degree 14 in [the route's data](mass_gap_swarm_20261221/route_c_crossover/mech3x_result.json). The cubic inequalities are tested with Arb before the conversion of display values to floating point. The numerical search for slopes supplies candidates only. This is a replay of the patched comparison with that table, leaving its class-II estimates, graph coverage and other analytic inputs to the earlier arguments. It provides no independent reconstruction of those inputs.

~~~sh
python3 -B scripts/wilson_endpoint_recovery.py
python3 -B scripts/wilson_endpoint_recovery.py --replay
~~~

The first command checks the rescaling margin against the saved audit and the new rate record. The second runs the direct comparison as well. The reported .0237 uses the stronger of the two successful inputs in the table.
