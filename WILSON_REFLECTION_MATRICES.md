# A spatially odd state as a field of skew matrices

28 December 2026 · Finite Wilson proof for review · [Use of the negative parity](WILSON_EVEN_FOLD_DEFECT.md) · [Triangle estimate](WILSON_SKEW_TRIANGLE.md)

## 1. A time transfer with an additional positivity property

Use the Haar Hilbert space on one spatial slice of the original isotropic $SU(2)$ Wilson theory. All periods are finite and at least six ticks. Write $y$ for an even spatial period direction, $u,v$ for the other two. Cut on the two site planes at $y=0,N_y/2$. Denote the tangential spatial links of these two planes collectively by $w$. Put all remaining spatial links on the first arc into $a$, including all normal links of this arc. Identify the second arc with the first by site reflection, writing $b$ for its reflected links with orientations corrected. Product Haar factors as $dw\,da\,db$. A wave function is a measurable field
$$
                    w\mapsto A_w(a,b)
$$
of Hilbert–Schmidt kernels on $\mathcal H=L^2(da)$ with squared norm $\int\|A_w\|_2^2\,dw$. Throughout, $\|\cdot\|_2$ on operators is Hilbert–Schmidt and the transpose swaps arguments **without** conjugation. The linear site reflection acts by $A_w\mapsto A_w^{\mathsf T}$.

Let $T$ be one time step divided by its largest eigenvalue, on the full slice space, including integration over the intervening temporal links. Then
$$
         (T A)_w=\int L_{w,z,\gamma}\,A_z\,L_{w,z,\gamma}^*
                                    \,dz\,d\gamma.                 \tag{1}
$$
Each $L$ has a real nonnegative kernel. Indeed $z$ denotes the same two walls on the next slice. Retain as $\gamma$ all temporal links based on the two walls. Every remaining temporal link belongs to exactly one arc. Every spatial or time-normal plaquette either lies entirely on the walls and their time continuations, or belongs to one arc with possibly part of its boundary on the walls. Assign the usual half spatial action at each end of the time step. Split the wall-only weights equally between the two arcs, and split the scalar Perron normalization the same way. After integrating the interior temporal links of one arc the resulting kernel is $L$. Reflection gives this identical kernel for the other arc because Wilson plaquette traces are orientation invariant. Thus the product of the two kernels, integrated in $z,\gamma$ and the two inner arc variables, gives (1). This uses the original gauge integral. The diagonal gauge projection must be kept when splitting the temporal links.

At a fixed regulator all these elementary kernels are bounded. Formula (1) takes positive semidefinite matrix fields to positive semidefinite matrix fields and does so also on finite block arrays. The normalized positive Perron function $\Psi$ can consequently be taken **both** positive as a spatial function and positive semidefinite as a kernel $\Psi_w$ for almost every $w$. Indeed start with the constant function one, a field of positive rank-one kernels. Iterate $T$ and use convergence in the Hilbert space to a positive multiple of $\Psi$ by compactness, strict kernel positivity and the positive transfer spectrum. The cone is closed in this norm, as seen by taking a subsequence with fiberwise Hilbert–Schmidt convergence.

## 2. Two modulus inequalities for a skew state

Suppose $A$ has unit norm and
$$
           T A=\lambda A,\qquad 0<\lambda\le1,\qquad
                      A_w^{\mathsf T}=-A_w .
$$
Use the two different kernels
$$
       B_w(a,b)=|A_w(a,b)|,\qquad
       C_w=(A_w^* A_w)^{1/2},\qquad D_w=(A_w A_w^*)^{1/2}.
$$
They are measurable fields with the same fiberwise Hilbert–Schmidt norm as $A$. The square roots can be obtained by spectral calculus or finite-rank approximation. Skew symmetry gives $D_w=C_w^{\mathsf T}$. The claims are
$$
              \langle B,TB\rangle\ge\lambda,\qquad
              \langle C,TC\rangle\ge\lambda .                       \tag{2}
$$
The first follows by taking absolute values in the positive kernel integral. For the second use a singular expansion
$A_w=\sum_i d_i(w)|u_i(w)\rangle\langle v_i(w)|$ at each fixed $w$. With the corresponding vectors primed at $z$, the integrand of $\langle A,TA\rangle$ is
$$
 \sum_{i,j}d_i(w)d_j(z)
       \langle u_i,L u'_j\rangle
       \overline{\langle v_i,L v'_j\rangle} .
$$
Its real part is at most half the sum of the corresponding expressions with both vectors from the $u$ lists and both from the $v$ lists. Those are the pairings for $D,C$. The computation holds first on finite truncations and passes by Hilbert–Schmidt convergence and boundedness of $L$. The resulting inequality is between measurable integrands, so no common choice of singular bases is required. Integrated, the two upper pairings are equal by reflection. This proves (2).

## 3. Which spectral projections contain the two kernels?

Suppose also that $A$ has definite transverse momentum, $p_y=0$, and is electric neutral. The positive transfer eigenvalue ensures that it is gauge invariant. Then $B$ is gauge invariant, neutral and fixed by all spatial translations. The field $C$ is gauge invariant, neutral and fixed by **transverse** translations. To check this, a transverse translation permutes the wall data and conjugates the kernels by the identical relabeling of the two arcs. A scalar phase drops out of $A^*A$. The two transverse flip seams can be chosen to act on the two arcs identically. A flip perpendicular to $y$ implementing the $y$ character can be placed on normal links in either one arc, acting on just one argument of $A$. Both placements fix $A$, since the two seams differ by a vertex gauge change. Thus $C$ is invariant on each argument by functional calculus, using $A U=A$ for the corresponding involution $U$ on the right. For interior vertex gauges the same argument applies separately in each arc with $U$ unitary. Indeed $A U=A$ for a group of unitaries implies $A^*A U=A^*A$ and its positive square root also acts on the fixed vectors only. At the two walls, vertex gauges act in the same way on the two arguments and on the common data. This proves the assertion. No commutation of an arbitrary longitudinal translation with the kernel square root is claimed.

Let $\Delta_0,\Delta_\perp$ be the one-step gaps for $1-T$ on the neutral fully translation-invariant and neutral transverse-invariant spaces, respectively, after removing $\Psi$ once. In the latter space longitudinal momentum is arbitrary. Both overlaps with $\Psi$ are real nonnegative, the second by the trace pairing of two positive operators. Therefore
$$
 \|B-\Psi\|^2\le 2(1-\lambda)/\Delta_0,\qquad
 \|C-\Psi\|^2\le 2(1-\lambda)/\Delta_\perp.                         \tag{3}
$$
Use the Rayleigh bounds (2) on each orthogonal remainder and $1-q\le1-q^2$ for the corresponding overlap $q\in[0,1]$. The [triangle estimate](WILSON_SKEW_TRIANGLE.md) gives a quantitative obstruction to both errors being small. The possible loss on a broad singular-value distribution matters in taking the continuum limit.

