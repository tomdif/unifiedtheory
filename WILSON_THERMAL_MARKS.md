# Two marks suffice for the thermal cube criterion

[Lean deductions](UnifiedTheory/Clay/YangMills/WilsonThermalMarks.lean) · [Axiom queries](scripts/CheckWilsonThermalMarks.lean) · [Thermal cube theorem](WILSON_THERMAL_OS_GAP.md)

The four-mark requirement in `WilsonThermalCubeGap.Data` can be replaced by a shorter two-mark bound. A second route permits this shorter bound to diverge with the cutoff and only matches two separations. Both routes use the same underlying positive transfer test. They do not establish the small-cube inequality.

## 1. The balanced separator

Use the notation of the [finite slice](UnifiedTheory/Clay/YangMills/WilsonThermalOSGap.lean). Put $T=2r$, $z(t)=\sum_i\lambda_i^t$, $H_i=\sum_b |u_{ib}|^2$ and

$$
 D(t)=\sum_i\lambda_i^t H_i .
$$

The matrix $u$ always uses the normalization of the **long** ring. In particular $D(T)=C(0)$. Put $G_{ih}=\sum_bu_{ib}\overline{u_{hb}}$. By Cauchy–Schwarz, $|G_{ih}|^2\le H_iH_h$. Thus the specific separator $s=r$ gives

$$
 \operatorname{repeated}(a,r)=\sum_{i,h}\lambda_i^r\lambda_h^r |G_{ih}|^2
 \ \le\ D(r)^2 . \tag{1}
$$

If the trace test succeeds at $k\le r$ with $0\le q\le1$, the usual trace extension gives $z(r)\le 1+q^r\le2$. An ordinary shorter-ring norm at most $K$ with the **same centering and collar** gives $D(r) z(T)\le K z(r)$, hence the four-mark bound $4K^2$. For a truncated spectrum the normalization identity or inequality must use the correct partition functions. The Lean lemma `repeated_of_normalized_pair` states the precise comparison it uses. Changing the centering to the short-ring mean without accounting for the mean difference is unjustified.

## 2. Deleting the excited initial rows

Let $\tilde u_{ih}=u_{ih}\mathbf 1_{\{i=0,\,h\ne0\}}$. The transfer spectrum and all cube data are unchanged. This auxiliary measurement has zero diagonal, zero excited moment, and

$$
 \widetilde C(n)=\sum_{h>0}|u_{0h}|^2\lambda_h^n\le C(0),
 \qquad \operatorname{repeated}(\tilde a,r)\le C(0)^2 .
$$

For $k\le T$, the cube test gives both $\lambda_i\le q$ for $i>0$ and $z(T)-1\le q^T$. For $t+d+n\le T$ the excited contribution satisfies

$$
 E(n)=\sum_{i>0,h}\lambda_i^{T-n}\lambda_h^n |u_{ih}|^2
 \le q^d D(t).
$$

Thermal centering gives $|u_{00}|^2\le (z(T)-1)C(0)\le q^dD(t)$. Combining the two bounds yields

$$
 0\le C(n)-\widetilde C(n)\le 2q^d D(t). \tag{2}
$$

Thus for each label it suffices that $q^d D(t)\to0$ and $t+d+N\le T$ eventually. The clocks $d,t$ may vary with the label and the regulator. `toData` constructs the original cube data for $N=2$. `toTest` uses $N=1$ and directly supplies the test needed in `WilsonThermalOSGap.exists_wilson_limit_with_gap`. In the latter case even the original measurement at $n=2$ is unrestricted. The uniform bound on $C(0)$ follows from matching at zero and the given Schwartz seminorms.

## 3. A bounded Wilson insertion

Write $B_F$ for an absolute bound for one uncentered mark. In a stationary slab law let $u_i$ be the normalized initial endpoint eigenfunction, and $v_h$ the orthonormal final endpoint family. These are the Perron-transformed functions in the stationary law. Suppose the marked transfer representation gives

$$
 Z\lambda_i^w |u_{ih}|^2 =
 \left|\left\langle v_h,(F-c)u_i\right\rangle\right|^2,
 \qquad Z\ge1,\quad |c|\le B_F .
$$

Here $w$ counts powers in the **squared** collar compensation. Bessel's inequality gives $\lambda_i^wH_i\le4B_F^2$ for every retained row. This argument uses no estimate on endpoint densities. The identity for the matrix entries and orthonormality are necessary inputs. `wilson_slab_row` uses the smeared Wilson observable and the mean under the actual Wilson probability. For a test $f$ of order $m$ and an observable character with absolute bound $B$, one can use $B_F=B^m\|f\|_1$ by [the finite smearing bound](UnifiedTheory/Clay/YangMills/WilsonSmearedObservable.lean).

Choosing $t=k+w$ gives $D(t)\le4B_F^2z(k)\le8B_F^2$. Thus $q^{T-k-w-N} B_F^2\to0$ suffices whenever there is room for the collar. This is useful when $k$ is half the thermal clock and $\log^+ B=o(k)$ with fixed physical label width. The growth condition is a restriction on the chosen trajectory. It does not follow just from the period going to infinity.

## 4. Countable spectra and a common finite section

Here is a paper argument for passing from a full positive transfer formula to a single finite section for all labels. This section is separate from the finite Lean projection. It avoids any demand for exact thermal centering after a spectral truncation.

Assume the actual normalized single-tick transfer is a positive self-adjoint contraction with discrete positive spectrum. Let $L$ ticks make one transfer clock, with $a L\to 2$ in physical units. Take the thermal period to be $T L$ ticks, $T=2r$, and write $\lambda_i$ for the positive eigenvalues of the $L$-tick transfer in Perron units. Assume $z(k)<\infty$ and the full trace test $z(k)^2\le(1+q^k)z(2k)$ with $0<q<1$. This is the same cube estimate before sorted truncation. It implies
$$
 z(s)-1\le q^s,\qquad s\ge k,
$$
also for real $s$, by bounding each excited $\lambda_i^{s-k}$ by $q^{s-k}$. Indeed $z(2k)\le z(k)$ first gives $z(k)-1\le q^k$.

Choose a common free collar of $gL$ **positive integer** ticks with $agL\to0$. One extra tick suffices. A label supported on a fixed positive-time interval has a marked block of $b$ ticks once the period is large enough. Put $W=2b/L$ and $Z=z(T)$. Assume the transfer representation of the long-ring centered observable $F-c$ has matrix $V$ in the eigenbasis, with
$$
 \sum_h |V_{ih}|^2\le4B_F^2,\quad
 \sum_i\lambda_i^{T-W/2}V_{ii}=0,\quad
 C(n)=\frac{1}{Z}\sum_{i,h}
 \lambda_i^{T-W-g-n}\lambda_h^{g+n}|V_{ih}|^2 . \tag{3}
$$
The first inequality follows from the stationary slab representation of §3. The last identity is the ordinary reflected trace with an inner free arc of $(g+n)L$ ticks and the complementary free arc of $(T-W-g-n)L$ ticks. The trace of a single centered mark gives the middle identity. Both free arcs must be positive to discard transfer zero modes. $W$ and $g$ may be fractional in these formulas, since the actual powers of the one-tick transfer are integers.

For fixed $N=1$ or $2$, assume $T-W-g-N\ge k$ eventually and
$$
 B_F^2 q^{T-W-g-N}\longrightarrow0 .
$$
Define $U_{ih}=Z^{-1/2}\lambda_i^{-(W+g)/2}\lambda_h^{g/2}V_{ih}$. The diagonal in (3) gives $\sum_i\lambda_i^T U_{ii}=0$, and $C(0)\le 4B_F^2 z(T-W-g)/Z\le 8 B_F^2$. Thus $|U_{00}|^2\le 8 B_F^2 q^T$ by thermal Cauchy–Schwarz. The excited initial rows in (3) cost at most $4B_F^2 q^{T-W-g-n}$. All sums used here converge by the row bound and $z(k)<\infty$.

Retain exactly the states with $\lambda_h>\eta$, $0<\eta<1$. This is a finite leading section containing the vacuum. Set the *only* nonzero entries of the auxiliary slice to $u_{0h}=Z^{-1/2}\lambda_h^{g/2}V_{0h}$ for retained $h>0$. Its diagonal vanishes identically. Omitting the other target states costs at most $4B_F^2\eta^g$ by the row bound. We obtain simultaneously for $0\le n\le N$
$$
 0\le C(n)-C_{\rm aux}(n)\le
 12 B_F^2 q^{T-W-g-N}+4 B_F^2\eta^g . \tag{4}
$$
The normalization here uses the **full** partition, which is allowed since the slice entries carry their own normalization.

At regulator $j\ge1$, choose $\eta_j^{g_j}=e^{-j}(1+B_j)^{-2j}$ using only the common character bound. For any fixed label of order $m$, $B_F^2\eta_j^{g_j}\le e^{-j}\|f\|_1^2$ for $j\ge m$. This gives one common finite section even for uncountably many labels. There is no claim that its rank is small. The omitted powers give the sorted tail required by the cube theorem. Define unused early marks to be zero where the fit fails. The error for each fixed label still tends to zero. Matching and the seminorm bound give $C_{\rm aux}(0)=O_f(1)$, and (1) yields the required four-mark estimate on this auxiliary section.

## 5. Rounding, the contact separation and what is left

The Lean theorem `wilson_pair_limit` identifies the actual reflected Wilson integral with the cutoff source up to a vanishing error under the same continuous seminorm bounds used in the reconstruction. It works for any integer step count $s_j$ with $a_j s_j\to 2t$, including $s_j=(g_j+n)L_j$ at $t=n$. Both observables use exactly the same test $f$. The subtraction uses the actual squared Wilson mean. The result requires no weak limit. When writing this integral as the correlation of two centered insertions in (3), use Wilson invariance under reflection and integer translations.

The proof treats a floor-cell reflection offset and a rounded translation together. Relative to the fixed reflected tensor, the moving tensor is a translation by the concatenation of the reflection offset in the first block and $a_j s_j-2t$ in the second. The displacement tends to zero. Translation continuity in the Schwartz space and a regulator-independent seminorm bound therefore make the difference of evaluations tend to zero. In particular placing a single free tick between the two marks at $n=0$ preserves the matched source.

The remaining transfer input is an actual Wilson realization of the positive traces, the stationary slab amplitudes and the centered trace identities (3), with a compatible clock and enough room for the marks. The countable truncation in §4 is a written argument. Lean proves the finite projection, the Bessel bound for slab coefficients, and the Wilson source comparison. It does not construct the transfer representation from the Wilson path integral, establish the required uniform seminorms or signal, or prove the small-cube numerical test.
