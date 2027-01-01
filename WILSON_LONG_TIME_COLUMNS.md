# Local spectral measures in long periodic time boxes

26 December 2026 · Proof for review · [First cone](WILSON_MOMENTUM_UPPER.md) · [Parallelograms](WILSON_MOMENTUM_PARALLELOGRAM.md) · [Column coupling](WILSON_COLUMN_COUPLING.md) · [Shortage theorem](WILSON_LOCAL_ENERGY_SHORTAGE.md)

## 1. Allowing a cold time direction

Use ordinary periodic four-dimensional Wilson integrals with spatial lengths $P,P,P$ and time length
$$
                 T=M P,\qquad 1\le M=M(P)\le P^a                 \tag{1}
$$
for any fixed $a$, with $P,M$ integers, $D$ ticks per physical unit and $s=PD\in4\mathbb N$. Take $D\to\infty$ at each $P$ before the large-period limit or use a diagonal satisfying the same ordered estimates. Use the one-reference pressure hypothesis A6 and positive axial and diagonal transfers of the first link. We spell out precisely the pressure input used here. After subtracting the true bulk at that regulator,
$$
          0\le\log Z(L_1,\ldots,L_4)
                    \le C\prod_i L_i                              \tag{2}
$$
in physical units when all lengths are above a fixed threshold, on the rectangles used at sufficiently fine spacing. This follows from separate monotonicity of pressure and a bound at one reference cube. Under the hypotheses of [the bulk limit](WILSON_UNIFORM_BULK_LIMIT.md) it is available. No estimate tending to zero with the lengths is needed.

Take uniformly bounded readings with fixed physical support as in the linked proofs. All of the following conclusions hold in these long boxes.

* With any coordinate as transfer time, positive finite-energy measures of local reflected readings have support in $E\ge\|\mathbf p\|_\infty$ in the limit, and the same volume estimates away from this cone as in the first link with the **short** length $P$ in the exponent and an adjusted logarithmic loss.
* The conditional mass orbits, angular densities and sums of spectra of [the conditional box theorem](WILSON_CONDITIONAL_BOXES.md) apply.
* Use the long direction for the columns. Keep the same spatial cells and signed transition differences as in the third and fourth links, but use $p_j=\lambda_j^{TD}/\sum_i\lambda_i^{TD}$ in Perron units. The column coupling and the exact-count and approximate-hole conclusions of those links hold unchanged.

These conclusions concern the limits on (1) themselves. We do not identify distinct infinite-volume limits.

## 2. Geometry for the first cone

For a pair of axes let $L$ be the shorter period and $B$ the longer. Here $L=P$, $B/L$ is an integer and $B$ can be $P$ as well. In the two-height diagonal coordinates $d_\pm=(1,\pm1)$, up to reflection or exchange of the axes, the primitive spatial period is $B d_-$, and the complementary column is $(L/2)d_++(L/2)d_-$. Indeed these are $(B,-B),(L,0)$ if the first axis has period $L$. Thus the diagonal clock has length $L/2$, with a unitary closing. The same reading is available with the roles of $+$ and $-$ interchanged.

Absorb the bulk subtraction into the transfers with its corresponding volume per tick. In grid ticks write $K$ for the positive diagonal transfer. Then
$$
        \operatorname{Tr} K^{s/4}
              \le Z(P/4,2B,L_3,L_4)
              \le \exp(C T P^3),                                  \tag{3}
$$
where $L_3,L_4$ are the remaining periods. For the first inequality the generators $(P/4)d_+$ and $B d_-$ contain an axial period of length $2B$ because $4B/P$ is integral. Read the other generator as time and drop its axial closing.

Fix a support radius $w$, a large constant margin $b$ as in [the first cone §2](WILSON_MOMENTUM_UPPER.md#2-two-diagonal-motions-and-the-joint-domain-of-continuation), and the two diagonal displacements $z_+,z_-$. At real values of one diagonal variable on its grid, the two marks are separated for $b<\Re z<P/2-b$ in the other clock. Moving this variable changes the two free gaps with opposite signs. At a crossing of the chosen seam use the unitary identification of the walls to place the seam in a free gap. In particular the closing is fixed during the continuation. The diagonal wall factorization uses the same untouched Wilson action, with positive integral kernels. Each occupied strip operator is bounded in kernel modulus by the power of the ordinary transfer for its thickness because the inserted mark has modulus at most one. Take the walls strictly outside every underlying link of the mark.

Here are bounds on the continuations including imaginary displacements. The total real clock is $s/2$ ticks. The two occupied strips can have equal fixed integer thickness $d=O_w(D)$ by adjusting the free gaps. If required to account for parity one can instead take two such thicknesses. Allocate integer parts of the two real free gaps to their neighboring strips to extend each occupied strip to thickness $s/4-1$. This is possible for large $P$, since the two original thicknesses are smaller and the sum of integer parts loses at most two ticks. Each extended strip is Hilbert–Schmidt with squared norm at most $\operatorname{Tr}K^{s/2-2}$. The remaining positive powers have total exponent two, the imaginary powers on the positive spectral subspace are contractions, and the closing is unitary. Since $\operatorname{Tr}K^u\le(\operatorname{Tr}K^{s/4})^{4u/s}$ for $u\ge s/4$, including the norm bound for the remaining powers gives a bound $\exp(C T P^3)$ on the continued trace. The normalization is at least one by (2). This argument uses integer powers for all kernels containing an insertion.

Consequently the separate strips used in the first cone proof survive with the same geometry. The log of the joint bound in its interior is now $O(P^{4+a})$, allowing the factors from the strip maps and their contour estimates. The ordinary transfer on the two vertical spatial edges of the maximum-principle rectangle still gives bound one in the mesh limit. In fact for a fixed real spatial separation near either edge the two compact supports can be put in separate half-period cells with room to spare. Split the translated complex powers at the interfaces. Each half-period kernel is dominated by the ordinary power on that half, so the two Hilbert–Schmidt norms together cost at most the normalizing trace. Both periods are even. This bound also applies when the spatial axis being displaced has length $T$.

Repeat [the first cone §§2–4](WILSON_MOMENTUM_UPPER.md#2-two-diagonal-motions-and-the-joint-domain-of-continuation). In the harmonic majorant one only needs to lose $C_{a,w}\log P$ more height to absorb a polynomial bound on the log. In particular for fixed $0<v<k$, uniformly over bounded readings with the given support, one still has
$$
 \limsup_D\nu\{E\le v,\ \|\mathbf p\|_\infty\ge k\}
        \le 12\exp[-P\Phi(k,v)+C_{a,w} k\log P],\qquad
 \Phi(k,v)=\max_{0\le h\le1/2}
       \left\{\frac{k}{\pi}\operatorname{arsinh}(\sin\pi h)-v h\right\}>0 .
                                                                    \tag{4}
$$
Here the measure on the left is at finite $P,D$, using the original signed ordered differences. In this argument the spatial phases are for ticks on the actual displaced period, the first cone's small-displacement tightness proof uses the same tick spacing $1/D$, and the delay used for (4) is at most $P/2$. The other tick parity is handled by changing the delay by a tick on the interior of a free gap. The bounded reflected estimates at a preceding and following delay control this change at fixed $P$. The hypothesis $\Re z>0$ on free gaps is only used with a positive margin.

## 3. Local limits and the column argument

The four axial continuations in [the spectral boundary proof §2](WILSON_SPECTRAL_ROUNDNESS.md#2-four-readings-of-the-same-pair) require (4) in all directions, a bounded zero-gap mass and fixed facing cuts at all sufficiently large separations in the limit. These have just been established or follow by boundedness and transfer positivity. They use no equality of the two large side lengths. Therefore the spectral boundary, [mass orbit](WILSON_MASS_ORBITS.md) and [angular density](WILSON_ANGULAR_CONTINUATIONS.md) arguments go through, including the spatial filters. Exchange of readings means evaluating the **same** separated pair along each axis. It does not require invariance under a permutation of the periods. The conditional step in [the box proof](WILSON_CONDITIONAL_BOXES.md) uses only coordinate reflections, translations, (4) and fixed-size support on the countable list. In particular the common invariant sigma field and its conditional reflection positivity are unchanged.

Here is an audit of the remaining finite-volume steps where the period matters.

1. In [the parallelogram proof](WILSON_MOMENTUM_PARALLELOGRAM.md) use time period $S=TD$ for the weights, $H=S/2-d$ for the two gaps about the pair slabs and $z(S)$ for their normalization. The four centers projected in space are still $0,x,y,x+y$ on the **same** spatial $P^3$ torus. The count (4) there and all its powers of $P$ are unchanged.
2. In its isolated-mark estimate the chosen direction is spatial. Its clock has $s$ ticks and its spatial slice now has one period $T$. The only pressure cost there is $\log z_a(s/2)-\log z_a(s)$ for that reading, where $z_a$ is in its own Perron units. This is bounded by $C T P^3$ using (2), so divided by $D$ it tends to zero in the **inner** limit. The shell sum and the bound (6) there follow without any change in the limiting constants.
3. In the two-pair reduction the first use of its (11) has total circle length $s$. The next use in time has total length $S$. The early and late groups are still half the **time** period apart. The endpoint selections have bounded supports after fixing the two comparison gaps. The proof takes all limits at those fixed gaps before sending either gap to infinity. Thus the limiting projections in §§4–5 there still give zero. This proves the required uniform Fourier-tail tightness in the individual columns.
4. In [the column proof](WILSON_COLUMN_COUPLING.md) every normalized diagonal and every reflected square now uses $S$ as the period in time. The slab widths, the delays used in polynomial approximation and the translations are bounded before the large-period limit. The spatial cells, alias threshold $\pi$ and profile normalization $P^3$ stay unchanged. The alias estimate uses (4), and the conditional density and invariant projections were just checked. Hence the joint strong $L^1$ compactness and coupling formula apply with $p_j$ as stated.
5. Finally the [shortage argument](WILSON_LOCAL_ENERGY_SHORTAGE.md) is a consequence of this coupling, positivity on mass orbits and addition within a component. Its product readings all use the same time thickness. A truncation growing like $\sqrt P$ in the spatial displacement still fits. This proves the assertions of §1.

## 4. Why a long clock helps

Use $T=P^5$ from now on, or any integer multiple of $P$ growing polynomially with $T/P^3\to\infty$. With $E_j=-D\log\lambda_j$ in Perron units,
$$
       \Pr_p(E_j>\epsilon)
              \le e^{-(T-t_0)\epsilon}\, z(t_0D)
              \le \exp[-(T-t_0)\epsilon+C_{t_0}P^3]                 \tag{5}
$$
for every fixed $\epsilon>0$. Here $t_0$ is a fixed integer above the reference threshold. The last estimate follows from (2) since the top exponent with the bulk subtraction is nonnegative. We used $z(TD)\ge1$. In particular the initial state of a typical column has **vanishing absolute excitation energy** in the ordered limits, with no lower bound on the actual full spectral gap.

For any band of positive signed differences $u<E_{ij}<v$, on these typical columns the final level has absolute energy below $v+\epsilon$. A bound on counts at **absolute** low energies is therefore useful for the shortage theorem. One need not show that a single finite-volume ground state carries most of the probability. This does not by itself give (5) for a cubic thermal period $T=P$.

