# Half-period translations in the magnetic and matching traces

29 December 2026 · Proof for review · [Ordinary argument](WILSON_HALF_SHIFT_AMPLIFICATION.md) · [Twists](WILSON_MATCHING_TWISTS.md) · [Checks](scripts/wilson_magnetic_shift_checks.py) · [Finite algebra](UnifiedTheory/Audit/WilsonMagneticShiftBounds.lean)

## 1. Two more single-volume tests

Work on the same four-dimensional isotropic $SU(2)$ Wilson lattices as in the [ordinary half-period proof](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length). Use the two symmetric sums over plaquette-sign backgrounds
$$
    D_\kappa=\tfrac18\sum_F(-1)^{\kappa\operatorname{pf}(F)} Z_F,\qquad
    \kappa=0,1,\qquad D_0=Z^*,\quad D_1=Z^\# .
$$
The background is a closed two-cochain with coefficients modulo two. $F$ records its periods in an integer basis of the four torus periods. When the first generator is time, let $a_i=F_{0i}$ and $m_i=F_{jk}$ for $\{i,j,k\}=\{1,2,3\}$. Then $\operatorname{pf}(F)=a\cdot m$ modulo two.

**Result.** All the implications in the first table of the ordinary argument hold with the ordinary trace replaced by either one of these sums throughout. In particular at an integer clock $n\ge2$, on one spatial cube of side $2n$, a sufficient condition is
$$
      D_\kappa(2n)/D_\kappa(n)^2\ge .85277
            \quad\text{or}\quad U_n^\kappa:=D_\kappa(n)/\ell^n-1\le .08698.    \tag{1}
$$
Here $\ell$ is the ordinary Perron value on that cube. The conclusion is a gap at least $.03290/(2n)$ in the selected trace on all spatial rectangles of sides at least $2n$. This includes the ordinary neutral spectrum. On a refining family with ticks per physical unit $d$ and $2n/d\le R$ this gives a neutral rate at least $.03290/R$ in physical units. The earlier [area induction](WILSON_FLUX_AREA_PROPAGATION.md#2-the-four-readings-needed) applies to the corresponding selected flux. Its Wilson-loop consequence requires the ordinary trace.

In the notation of the [two-flux test](WILSON_MATCHING_TWISTS.md#1-finite-test-without-an-electric-vacuum-assumption) put $N=Z_0^0$, $P^0_n=N(2n)/N(n)^2$ and $\tau_n=(Z_{\{23\}}-Z_{\{23,01\}})/N(n)$, the latter at time $n$. One alternative to (1) is
$$
                  P^0_n\ge .900,\qquad \tau_n\le .00845 .                     \tag{2}
$$
Indeed $N(n)/\ell^n-1\le .05573$ by the largest atom and two-mass bound of the ordinary argument. By [the edge comparison (6)](WILSON_MATCHING_TWISTS.md#3-one-difference-controls-all-seven-extra-sums), $D_1(n)/N(n)\le1+7\tau_n/2$. The product of the two bounds is below $1.08698$. None of these physical input estimates is established here.

The issue is that a bare spatial permutation need not preserve the placement of the magnetic signs. Even after repair a full spatial period can act by a center flip. The following construction controls that flip and the sign in the shifted trace simultaneously.

## 2. Translations and reflections on the projected sectors

All cochains in this section have coefficients in $\mathbb F_2$. Use spatial coordinates $0,\ldots,L_i-1$ and let $h_i$ be the one-cochain on the $i$ circle supported at the wrap edge. Represent $m$ on spatial plaquettes by
$$
       B_m=\sum_{i<j} M_{ij}h_i h_j,\qquad M_{ij}=M_{ji}=m_k,\quad M_{ii}=0 .
$$
Juxtaposition between distinct axes is the external product of cellular cochains, pulled back to the product. In particular its differential obeys the product rule, with no sign needed.

Work first with the group of independent integer translations and reversals of the **covering** coordinates. Let $g_i(x_i)=s_i x_i+d_i$, $s_i=\pm1$, and set
$$
       f_i^g(x_i)=\left\lfloor(s_i x_i+d_i)/L_i\right\rfloor\bmod 2,\qquad
       g^*h_i=h_i+\delta f_i^g.
$$
Use the indicated representatives of $x_i$. The edge equation follows by counting crossings of the cut on a unit step, including a possible crossing at the source seam of the original coordinate. Counting carries gives $f_i^{gg'}=f_i^{g'}+(g')^*f_i^g$. Define a one-cochain
$$
 C_g=\sum_{i<j} M_{ij}
               \left(f_i^g h_j+(g^*h_i) f_j^g\right).                         \tag{3}
$$
Then
$$
 \delta C_g=B_m+g^*B_m,\qquad
 C_{g'}+(g')^*C_g+C_{gg'}
              =\delta\sum_{i<j}M_{ij}((g')^* f_i^g) f_j^{g'}.                 \tag{4}
$$
For example with $A=f^{g'}$ and $B=(g')^*f^g$, the two terms left after cancellation in the second identity for $ij$ are $B_i\delta A_j+(\delta B_i)A_j$.

Act on a cut field by pulling back by $g$ and multiplying its links by $(-1)^{C_g}$. A reversed edge uses the inverse link. This preserves Haar measure, the magnetic plaquette weight by (4) and the electric kernel since the same sign is applied at both ends. It respects vertex gauge equivalence, so the resulting unitaries commute with the projected magnetic transfer. The second identity in (4) removes the composition error on vertex-invariant functions. The pullbacks of the center flips $h_i$ differ from them by exact cochains, hence the unitaries preserve each electric sector.

For a translation by the full $i$ period, $C_g=\sum_j M_{ij}h_j$. Its action on electric character $e$ is $(-1)^{(Me)_i}$. Over $\mathbb F_2$, $Mm=0$. Thus on **both** $e=0$ and $e=m$ we have the ordinary finite translation group with its separate spatial reflections. In particular on a side $2s$ with $s$ even the odd momentum indices occur in distinct opposite pairs, also independently in several directions. The ordinary vacuum in $m=e=0$ is invariant. These are precisely the momentum and vacuum properties used by the [quadratic sum bound](WILSON_HALF_SHIFT_AMPLIFICATION.md#3-what-the-seven-inequalities-buy).

## 3. Rotating the closing

Let the periods be $u=(t,v)$, $w_i=(0,L_i e_i)$, $0\le v_i<L_i$, with $e_i$ here the coordinate unit vectors. The quotient of the cubical lattice by the period lattice is a cellulation of the four-torus. The signs on any two homologous two-cycles have equal product for a closed background. Classes with all six periods equal differ by a coboundary, by the cellular cohomology of a torus, and therefore give the same Wilson integral by changing link signs. Equivalently the six classes dual to the coordinate two-tori in period coordinates are the six products of circle generators. A change of integer basis acts by congruence on the alternating form $F$. Its Pfaffian is invariant modulo two since the basis change has determinant $\pm1$. One can also check this on interchanges, negations and adding one basis element to another. Consequently both $D_\kappa$ on this quotient are independent of the period presentation.

To identify the spectral insertion exactly, use $g(x)=x-v$ and at the last time layer identify with the initial field pulled back by $g$, with link signs $C_g$ and any further center flip $\sum a_i h_i$. This corresponds to spatial background $B_m$ in the interior and to the seam signs $C_g+\sum a_i h_i$ on the last time plaquettes. Indeed the time plaquette compares the last cut with just this translated initial link. The spatial weights agree across the cut by (4). The signs are closed, since at the seam their differential compensates the change from $B_m$ to $g^*B_m$. These statements may equally be checked before integrating the time links giving the vertex projection.

The spatial periods of the resulting two-cochain are $m$. Compute its other periods by joining the origin to $v$ along spatial coordinate steps without crossing a cut and then traveling through time at $v$. This path represents $u$. Sweep it once around $w_j$. The spatial contribution is zero, because any moving direction distinct from $j$ has no cut on that path. Portions parallel to $j$ have zero two-area. In the time part every transverse $f_i^g(v_i)$ vanishes. Thus (3) integrates to zero on the seam of this strip and the further flip contributes precisely $a_j$. The six signs used in the closing are therefore the periods in this basis, with **no additional temporal character**.

Write $R_m(v)$ for the resulting translation insertion without the further flip, using the trace convention just described. Fourier summation in the three temporal bits yields
$$
 D_\kappa(t,v)=\sum_m
       \operatorname{Tr}\!\left(P_{\kappa m} T_m^t R_m(v)\right).             \tag{5}
$$
Here $P_e$ is the electric projection. The choice of inverse action on functions is harmless since the two translation directions are conjugate by reflection on these sectors. At $v=0$ this is the [rectangular spectral representation](WILSON_MATCHING_TWISTS.md#2-matching-the-two-fluxes) with unit multiplicities and top $\ell$. At half-period shifts (5) permits the determinant-one change of basis and rotation in [§2 of the ordinary proof](WILSON_HALF_SHIFT_AMPLIFICATION.md#2-the-half-shifts-and-their-absolute-bounds). In the rotated clock the modulus of the excited trace with unitary insertion is bounded by the unshifted excited trace. This suffices even if the signed shifted sum itself has either sign.

Consequently the absolute bounds for all seven shifts, the reflection multiplicities, the pressure comparison and the intermediate-period interpolation all hold for each fixed $\kappa$. This proves §1. The [ordinary arithmetic](scripts/wilson_half_shift_steps.py) is unchanged. The [cochain tests](scripts/wilson_magnetic_shift_checks.py) check the signs in small cells and the [Lean file](UnifiedTheory/Audit/WilsonMagneticShiftBounds.lean) checks selected algebraic identities. They do not formalize the gauge transfer or the physical hypothesis.
